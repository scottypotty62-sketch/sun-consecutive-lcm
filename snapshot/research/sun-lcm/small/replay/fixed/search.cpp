// Independent meet-in-the-middle certificate search for Sun's consecutive product problem.
// g++ -std=c++17 -O3 -Wall -Wextra search.cpp -o search
// ./search 11 k11.tsv
// A row consists of (r modulo P, c_0,...,c_{k-1}). A separate arithmetic verifier
// accepts or rejects the entire file without depending on this search algorithm.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <random>
#include <string>
#include <tuple>
#include <vector>
#include <sys/resource.h>

using namespace std;
constexpr int MAXK=12;
using Coeff=array<uint16_t,MAXK>;
struct Half{
    int moment;
    uint32_t word;
    bool operator<(const Half& h)const{return tie(moment,word)<tie(h.moment,h.word);}
};
struct Row{
    short r=-1;
    Coeff a{};
};
int K,S,P,trial;
long long fac[MAXK+1];
int lastTarget;
int leftToCover;
vector<Row> witnesses;
vector<int> menus[MAXK];
vector<int> positions[2];
vector<vector<Half>> halves[2];
long long pairCount=0;

void generate(int side,int depth,int budget,int sum,int moment,uint32_t code){
    if(depth==(int)positions[side].size()){
        halves[side][sum].push_back({moment,code});
        return;
    }
    int i=positions[side][depth];
    auto &menu=menus[i];
    for(int u=0;u<(int)menu.size();u++){
        int c=menu[u],cost=c-menu[0];
        if(cost>budget) break;
        generate(side,depth+1,budget-cost,sum+c,moment+i*c,code*menu.size()+u);
    }
}
void decode(int side,uint32_t code,Coeff &a){
    auto &idx=positions[side];
    for(int j=(int)idx.size()-1;j>=0;j--){
        int i=idx[j];
        a[i]=menus[i][code%menus[i].size()];
        code/=menus[i].size();
    }
    assert(code==0);
}
void distinct(vector<Half>&h){
    sort(h.begin(),h.end());
    h.erase(unique(h.begin(),h.end(),[](Half a,Half b){return a.moment==b.moment;}),h.end());
}
int setup(int r){
    int budget=S;
    for(int i=0;i<K;i++){
        long long cap=fac[i]*fac[K-1-i],need=1;
        for(int p:{2,3,5,7,11}){
            if(p>=K)break;
            int largest=p;
            while(largest<=K/p)largest*=p;
            if((r+i)%gcd(largest,P)==0){
                for(long long v=cap;v%p==0;v/=p)need*=p;
            }
        }
        budget-=need;
        if(budget<0)return -1;
        auto& menu=menus[i];
        menu.clear();
        for(int d=need;d<=S;d+=need)if(cap%d==0)menu.push_back(d);
        assert(!menu.empty()&&menu[0]==need);
    }
    for(int i=0;i<K;i++){
        auto& m=menus[i];
        while(m.back()>budget+m[0])m.pop_back();
    }
    return budget;
}
void certify(int r){
    int budget=setup(r);
    if(budget<0)return;
    // Search smaller submenus first. We never infer impossibility from an empty pass.
    int lengths[MAXK];
    double size=1;
    for(int i=0;i<K;i++){lengths[i]=menus[i].size();size*=lengths[i];}
    while(K==11 && size>2.6e12){
        int i=int(max_element(lengths,lengths+K)-lengths);
        size/=lengths[i]; lengths[i]--;size*=lengths[i];
    }
    mt19937 gen(719+r*383+trial*751);
    for(int i=0;i<K;i++) if(int(menus[i].size())>lengths[i]){
        auto &v=menus[i];
        // Stratified samples, retaining each endpoint.
        vector<int> w;
        for(int j=0;j<lengths[i];j++){
            int lo=j*v.size()/lengths[i];
            int hi=(j+1)*v.size()/lengths[i];
            w.push_back(j==0?v.front():j+1==lengths[i]?v.back():v[lo+gen()%(hi-lo)]);
        }
        v=w;
    }
    int weight=0;
    double best=1e80;
    for(int s=1;s<(1<<(K-1));s++){
        double counts[]={1,1};
        for(int i=0;i<K;i++)counts[(s>>i)&1]*=menus[i].size();
        if(max(counts[0],counts[1])<best){
            best=max(counts[0],counts[1]);weight=s;
        }
    }
    // Avoid allocating over 250 MiB in the meet-in-the-middle join.
    if(best>7400000){printf("r=%d skip wide branch %.0f\n",r,best);return;}
    for(int side=0;side<2;side++){
        auto &idx=positions[side];
        idx.clear();
        halves[side].clear();halves[side].resize(S+1);
        for(int i=0;i<K;i++)if(((weight>>i)&1)==side)idx.push_back(i);
        generate(side,0,budget,0,0,0);
    }
    int newRows=0;
    long long startPairs=pairCount;
    const int shift=r*S;
    for(int a=0;a<=S;a++){
        auto& L=halves[0][a]; auto& R=halves[1][S-a];
        if(L.empty()||R.empty())continue;
        distinct(L);distinct(R);
        pairCount+=(long long)L.size()*R.size();
        for(Half l:L)for(Half h:R){
            int key=shift+l.moment+h.moment;
            if(key>=lastTarget)key-=lastTarget;
            assert(0<=key&&key<lastTarget);
            if(witnesses[key].r<0){
                Row &w=witnesses[key];w.r=r;
                decode(0,l.word,w.a);decode(1,h.word,w.a);
                newRows++;leftToCover--;
                int flip=(lastTarget-key)%lastTarget;
                if(K==11 && witnesses[flip].r<0){
                    Row &mate=witnesses[flip];mate.r=(2*P-(K-1)-r)%P;
                    reverse_copy(w.a.begin(),w.a.begin()+K,mate.a.begin());
                    newRows++;leftToCover--;
                }
            }
        }
    }
    printf("r=%2d, minimum sum=%4d, pairs=%lld, new=%5d, remaining=%d\n",
           r,S-budget,pairCount-startPairs,newRows,leftToCover);
    fflush(stdout);
}
int main(int argc,char**argv){
    if(argc!=3 || (string(argv[1])!="10" && string(argv[1])!="11"))return 2;
    K=atoi(argv[1]);S=K==10?7560:32400;P=60;
    assert(3<=K&&K<=MAXK&&S>0&&P>=K&&1LL*S*P<=2500000&&S<=60000);
    fac[0]=1;
    for(int i=1;i<=K;i++)fac[i]=fac[i-1]*i;
    leftToCover=lastTarget=P*S;witnesses.resize(P*S);
    printf("k=%d S=%d P=%d, total classes=%d\n",K,S,P,lastTarget);
    if(K==10){
      for(int r=0;r<P&&leftToCover;r++)certify(r);
    }else for(trial=0;trial<64&&leftToCover;trial++){
      for(int r : {1,7,13,19,25,55,17,9,4,6,8,5,18,16,21,22,54,53}){
        if(leftToCover && (trial<2||r==1))certify(r);
      }
      printf("TRIAL %d left=%d\n",trial,leftToCover);
    }
    struct rusage stats;
    getrusage(RUSAGE_SELF,&stats);
    printf("total pairs=%lld, remaining=%d, peak RSS (KiB)=%ld\n",pairCount,leftToCover,stats.ru_maxrss);
    if(leftToCover){
        for(int q=0;q<P;q++){
            int missing=count_if(witnesses.begin()+q*S,witnesses.begin()+q*S+S,[](Row x){return x.r<0;});
            if(missing)printf("q=%d misses %d\n",q,missing);
        }
        return 1;
    }
    FILE* f=fopen(argv[2],"w");
    if(!f)return 3;
    for(auto &w:witnesses){
        fprintf(f,"%d",w.r);
        for(int j=0;j<K;j++)fprintf(f,"\t%d",w.a[j]);
        fputc('\n',f);
    }
    return fclose(f)!=0 || leftToCover>0;
}
