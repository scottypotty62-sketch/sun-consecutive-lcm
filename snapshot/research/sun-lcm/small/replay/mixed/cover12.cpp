// k = 12. Construct coefficient witnesses, then check them with integer arithmetic.
// g++ -O3 -std=c++17 -Wall -Wextra cover12.cpp -o cover12
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <ctime>
#include <numeric>
#include <stdexcept>
#include <vector>
#include <sys/resource.h>

using namespace std;
constexpr int k=12, P=120, M=1080000, period=P*M;
constexpr int slopes[]={360000,270000,216000,180000,135000};
constexpr int tail=11*360000;
constexpr int primes[]={2,3,5,7,11};
using Coeff=array<int,k>;
using Word=uint64_t;
using Wide=__uint128_t;
void check(bool value,const char* message){
    if(!value)throw runtime_error(message);
}

// Only the following section is trusted for the infinite tail.
// The search may fail or be incomplete without compromising the validity of an acceptance.
struct Auditor{
    Coeff cap{};
    array<Coeff,P> required{};
private:
    vector<unsigned char> covered;
public:
    bool has(int j)const{return covered.at(j)!=0;}
    int left=period;
    int progressions=0;
    long long integerChecks=0;
    Auditor(): covered(period,0) {
        for(int i=0;i<k;i++){
            cap[i]=1;
            for(int j=0;j<k;j++)if(j!=i)cap[i]*=abs(i-j);
        }
        int D=P;
        for(int i=1;i<=k;i++)D=lcm(D,i);
        for(auto& row:required)row.fill(1);
        for(int p:primes){
            int H=p;
            while(H*p<=k)H*=p;
            for(int r=1;r<=D;r++)for(int i=0;i<k;i++)if((r+i)%H==0){
                int pp=1;
                while(cap[i]%(pp*p)==0)pp*=p;
                required[r%P][i]=lcm(required[r%P][i],pp);
            }
        }
        printf("Start representatives checked for primes %d\n",D);
    }
    // A redundant direct test on one instance of each accepted progression.
    void check_first(int z,int S,int R,int T,const Coeff& c){
        int stride=P*S;
        int n=tail+(z-tail%stride+stride)%stride;
        check(n>T && (n-T)%S==0,"invalid first sum");
        int r=(n-T)/S;
        check(0<r && r+11<=160 && r%P==R,"invalid first start");
        Wide product=1,multiple=1;
        int sum=0;
        for(int i=0;i<k;i++){
            int x=c[i]*(r+i);
            sum+=x;
            product*=r+i;
            // The checked c_i divide cap[i], so each x divides the whole product.
            // All intermediate LCMs divide it too, and 160^12 fits in 128 bits.
            int common=gcd(x,int(multiple%x));
            multiple*=x/common;
        }
        check(sum==n && product==multiple,"direct arithmetic failed");
        integerChecks++;
    }
    int accept(int S,int R,const Coeff& c){
        check(0<S && S<=360000 && M%S==0 && 0<=R && R<P,"bad progression");
        int sum=0,T=0;
        for(int i=0;i<k;i++){
            check(0<c[i] && c[i]<=S && cap[i]%c[i]==0,"invalid divisor");
            check(c[i]%required[R][i]==0,"invalid prime saturation");
            sum+=c[i];T+=i*c[i];
        }
        check(sum==S && T<tail,"incorrect slope or offset");
        int z=(S*R+T)%(P*S);
        check_first(z,S,R,T,c);
        progressions++;
        for(int u=z;u<period;u+=P*S)if(!covered[u]){covered[u]=1;left--;}
        return z;
    }
    void final_test(){
        check(left==0,"missing residue classes");
        for(auto b:covered)check(b==1,"invalid coverage field");
        printf("Covered all %d residues with %d progressions. Direct integer checks %lld.\n",
             period,progressions,integerChecks);
    }
};
Auditor audit;

// Everything below proposes witnesses only. It has no direct write access to coverage.
struct BitRow{
    vector<Word> v;
    int lo=0,hi=-1;
    void allocate(int size){v.assign((size+63)/64+12,0);lo=int(v.size());hi=-1;}
    bool contains(int t)const{return t>=0 && (t>>6)<int(v.size()) && ((v[t>>6]>>(t&63))&1);}
    void set(int t){int x=t>>6;v[x]|=Word(1)<<(t&63);lo=min(lo,x);hi=max(hi,x);}
    void erase(int t){v[t>>6]&=~(Word(1)<<(t&63));}
    void add(const BitRow& src,int shift){
        if(src.hi<0)return;
        int d=shift>>6,b=shift&63;
        check(src.hi+d+1<int(v.size()),"insufficient DP padding");
        lo=min(lo,src.lo+d);hi=max(hi,src.hi+d+(b!=0));
        if(b==0){
            for(int i=src.lo;i<=src.hi;i++)v[i+d]|=src.v[i];
        }else{
            for(int i=src.lo;i<=src.hi;i++){
                Word w=src.v[i];
                v[i+d]|=w<<b;v[i+d+1]|=w>>(64-b);
            }
        }
    }
    // Pending moments at t, packed in 64 consecutive bits.
    Word word_at(int t)const{
        int a=t>>6,b=t&63;
        if(a>=int(v.size()))return 0;
        Word w=v[a]>>b;
        if(b && a+1<int(v.size()))w|=v[a+1]<<(64-b);
        return w;
    }
};
using Grid=vector<BitRow>;
struct Slot{
    int index;vector<int> menu;
};
array<vector<int>,k> divisors;
void prepare_menus(){
    for(int i=0;i<k;i++){
        int A=audit.cap[i];
        for(int d=1;d<=A/d;d++)if(A%d==0){
            divisors[i].push_back(d);
            if(d!=A/d)divisors[i].push_back(A/d);
        }
        sort(divisors[i].begin(),divisors[i].end());
    }
}

struct Builder{
    const int R,S,q,stride;
    vector<unsigned char>& wanted;
    vector<Slot> heavy,light;
    vector<Grid> stages;
    vector<BitRow> pending;
    vector<int> counts;
    vector<vector<int>> last;
    Coeff c{};
    int hmin=0,hmax=0,remain=0;
    Builder(int R,int S,int q,vector<unsigned char>& wanted)
      :R(R),S(S),q(q),stride(S*P),wanted(wanted),pending(q),counts(q,0),last(q){}
    bool setup(){
        auto& lower=audit.required[R];
        if(accumulate(lower.begin(),lower.end(),0)>S)return false;
        // Five unscaled positions, favoring slots with diverse small choices.
        vector<pair<double,int>> score;
        for(int i=0;i<k;i++){
            int count=0,nscaled=0,first=0;
            for(int d:divisors[i])if(d%lower[i]==0){
                count++;
                if(d%q==0){
                    nscaled++;
                    if(!first)first=d;
                }
            }
            double value=!nscaled?1e12:count/pow(nscaled,0.3)+
                (first-lower[i])*200.0/S+max(0.,(first-lower[i])*2000.0/S-45.);
            score.emplace_back(value,i);
        }
        sort(score.rbegin(),score.rend());
        int lo=0;
        for(int u=0;u<k;u++){
            int i=score[u].second;
            Slot t{i,{}};
            if(u<5){
                lo+=lower[i];
                for(int d:divisors[i])if(d%lower[i]==0 && d<=max(1700,lower[i]))
                    t.menu.push_back(d);
                light.push_back(t);
            }else{
                for(int d:divisors[i])if(d%lower[i]==0 && d%q==0 && d<=S)
                    t.menu.push_back(d/q);
                if(t.menu.empty())return false;
                hmin+=t.menu.front();
                heavy.push_back(t);
            }
        }
        hmax=(S-lo)/q;
        if(hmax<hmin)return false;
        auto smaller=[](const Slot&a,const Slot&b){return a.menu.size()<b.menu.size();};
        sort(heavy.begin(),heavy.end(),smaller);sort(light.begin(),light.end(),smaller);
        for(int d:light.back().menu)last[d%q].push_back(d);
        for(auto& row:pending)row.allocate(11*S/q+2);
        for(int T=1;T<11*S;T++){
            int z=R*S+T;
            if(z>=stride)z-=stride;
            if(wanted[z]){pending[T%q].set(T/q);counts[T%q]++;remain++;}
        }
        return remain>0;
    }
    void build_grid(){
        // Stage j records all attainable (scaled sum,scaled moment) for j heavy choices.
        stages.resize(heavy.size()+1);
        for(auto& g:stages)g.resize(hmax+1);
        stages[0][0].allocate(1);stages[0][0].set(0);
        int required=hmin;
        for(int a=0;a<int(heavy.size());a++){
            auto& slot=heavy[a];
            required-=slot.menu[0];
            auto& src=stages[a];auto& dst=stages[a+1];
            for(int sum=0;sum<=hmax;sum++)if(src[sum].hi>=0){
                for(int x:slot.menu){
                    if(x+sum+required>hmax)break;
                    auto& row=dst[sum+x];
                    if(row.v.empty())row.allocate(11*(sum+x)+1);
                    row.add(src[sum],x*slot.index);
                }
            }
        }
    }
    void emit(int sum,int moment,int T){
        // Recover a single actual vector from the search grid before accepting a residue.
        for(int a=int(heavy.size())-1;a>=0;a--){
            auto& slot=heavy[a];
            int pos=slot.index;
            bool ok=false;
            for(int x:slot.menu){
                if(x>sum)break;
                if(stages[a][sum-x].contains(moment-pos*x)){
                    sum-=x;moment-=pos*x;c[pos]=q*x;
                    ok=true;break;
                }
            }
            check(ok,"grid traceback failed");
        }
        check(!sum && !moment,"traceback stopped early");
        int z=audit.accept(S,R,c);
        check(z==(R*S+T)%stride,"inconsistent search proposal");
        wanted[z]=0;
        Coeff mirror=c;reverse(mirror.begin(),mirror.end());
        int other=audit.accept(S,(2*P-R-11)%P,mirror);
        check(other==(stride-z)%stride,"inconsistent reflection");
        wanted[other]=0;
    }
    void merge(int sum,int lowMoment){
        int u=lowMoment%q;
        if(counts[u]==0)return;
        const auto& row=stages.back()[sum];
        int delta=lowMoment/q;
        auto& dst=pending[u];
        for(int j=row.lo;j<=row.hi && counts[u];j++){
            int start=j*64+delta;
            Word v=row.v[j];
            if(!v)continue;
            v&=dst.word_at(start);
            while(v){
                int bit=__builtin_ctzll(v);
                int jx=j*64+bit;
                int t=(start+bit)*q+u;
                if(wanted[(R*S+t)%stride])emit(sum,jx,t);
                dst.erase(start+bit);counts[u]--;remain--;
                v&=v-1;
            }
        }
    }
    void visit(int pos,int budget,int offset){
        if(remain==0 || budget<hmin*q)return;
        auto& s=light[pos];
        if(pos==int(light.size())-1){
            for(int d:last[budget%q]){
                int high=(budget-d)/q;
                if(high<hmin)break;
                if(high>hmax)continue;
                c[s.index]=d;
                merge(high,offset+s.index*d);
            }
        }else{
            for(int d:s.menu){
                if(d>budget-hmin*q)break;
                c[s.index]=d;
                visit(pos+1,budget-d,offset+s.index*d);
            }
        }
    }
    void run(){if(setup()){build_grid();visit(0,S,0);}}
};
void search(int S,int q){
    int D=S*P;
    vector<unsigned char> wanted(D,0);
    for(int i=0;i<period;i+=D)for(int j=0;j<D;j++)if(!audit.has(i+j))wanted[j]=1;
    for(int r=0;r<P;r++){
        if(r>(2*P-11-r)%P)continue;
        Builder(r,S,q,wanted).run();
        if(!audit.left)break;
        if(r%15==14)printf("  R=%d S=%d q=%d left=%d CPU=%.1f\n",r,S,q,audit.left,double(clock())/CLOCKS_PER_SEC);
        fflush(stdout);
    }
    struct rusage stats;
    getrusage(RUSAGE_SELF,&stats);
    printf("S=%d q=%d left=%d accepted=%d CPU=%.1f peak KiB=%ld\n",
         S,q,audit.left,audit.progressions,double(clock())/CLOCKS_PER_SEC,stats.ru_maxrss);
    fflush(stdout);
}
int main(){
    prepare_menus();
    for(int q:{168,126})for(int S:slopes)if(audit.left)search(S,q);
    audit.final_test();
}
