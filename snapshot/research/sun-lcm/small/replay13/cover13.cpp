// k = 13. Construct coefficient witnesses, then check them with integer arithmetic.
// g++ -O3 -std=c++17 -Wall -Wextra cover13.cpp -o cover13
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
constexpr int k=13, P=120, M=12960000, period=P*M;

constexpr int tail=12*M;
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
    vector<Word> covered;
public:
    bool has(int j)const{return (covered[j>>6]>>(j&63))&1;}
    int left=period;
    long long progressions=0;
    long long integerChecks=0;
    Auditor(): covered((period+63)/64,0) {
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
        int n=tail+(z-tail%stride+1LL*stride)%stride;
        check(n>T && (n-T)%S==0,"invalid first sum");
        int r=(n-T)/S;
        check(0<r && r+12<=347 && r%P==R,"invalid first start");
        Wide product=1,multiple=1;
        long long sum=0;
        for(int i=0;i<k;i++){
            long long x=1LL*c[i]*(r+i);
            sum+=x;
            product*=r+i;
            // The checked c_i divide cap[i], so each x divides the whole product.
            // All intermediate LCMs divide it too, and 347^13 fits in 128 bits.
            long long common=gcd(x,static_cast<long long>(multiple%x));
            multiple*=x/common;
        }
        check(sum==n && product==multiple,"direct arithmetic failed");
        integerChecks++;
    }
    int accept(int S,int R,const Coeff& c){
        check(720000<=S && S<=M && M%S==0 && 0<=R && R<P,"bad progression");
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
        for(long long u=z;u<period;u+=P*S)if(!has(u)){
            covered[u>>6]|=Word(1)<<(u&63);
            left--;
        }
        return z;
    }
    void final_test(){
        check(left==0,"missing residue classes");
        for(int j=0;j<period;j++)check(has(j),"invalid coverage field");
        printf("Covered all %d residues with %lld progressions. Direct integer checks %lld.\n",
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
    int index,base,scale;vector<int> menu;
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

struct Choices{
    vector<Slot> positions;
    vector<Grid> layers;
    int maxsum;
    void build(int size){
        check(0<=size && size<=4000,"unexpected DP size");
        maxsum=size;
        auto smaller=[](const Slot&a,const Slot&b){return a.menu.size()<b.menu.size();};
        stable_sort(positions.begin(),positions.end(),smaller);
        layers.resize(positions.size()+1);
        for(auto& g:layers)g.resize(size+1);
        layers[0][0].allocate(1);layers[0][0].set(0);
        for(int j=0;j<int(positions.size());j++){
            auto& s=positions[j];
            auto& src=layers[j];
            auto& dst=layers[j+1];
            for(int a=0;a<=size;a++)if(src[a].hi>=0){
                for(int b:s.menu){
                    if(a+b>size)break;
                    if(dst[a+b].v.empty())dst[a+b].allocate(12*(a+b)+1);
                    dst[a+b].add(src[a],b*s.index);
                }
            }
        }
    }
    const BitRow& row(int s)const{return layers.back()[s];}
    void recover(int sum,int moment,Coeff& c)const{
        for(int j=int(positions.size())-1;j>=0;j--){
            const auto& slot=positions[j];
            bool ok=false;
            for(int b:slot.menu){
                if(b>sum)break;
                if(layers[j][sum-b].contains(moment-b*slot.index)){
                    sum-=b;moment-=b*slot.index;
                    c[slot.index]=slot.base+slot.scale*b;
                    ok=true;break;
                }
            }
            check(ok,"traceback failed");
        }
        check(sum==0 && moment==0,"incomplete traceback");
    }
};
struct Builder{
    int S,R,q,mask,limit,stride;
    Choices heavy,light;
    vector<int> center,counts;
    vector<BitRow> pending;
    int base=0,moment=0,remain=0;
    Coeff c{};
    Builder(int s,int r,int factor,int m,int lim)
      :S(s),R(r),q(factor),mask(m),limit(lim),stride(s*P),counts(q,0),pending(q){}
    bool wanted(int t)const{
        // Test whether any representative in the common period is still uncovered.
        int z=(R*S+6*(S%7)+7*t)%stride;
        for(long long v=z;v<period;v+=stride)if(!audit.has(v))return true;
        return false;
    }
    bool setup(){
        int bound=12*(S/7);
        for(auto& dst:pending)dst.allocate(bound/q+1);
        for(int t=0;t<=bound;t++)if(wanted(t)){
            pending[t%q].set(t/q);counts[t%q]++;remain++;
        }
        if(!remain)return false;
        for(int i=0;i<k;i++){
            int req=audit.required[R][i];
            if(i==6){
                for(int d:divisors[i])
                    if(d<=S && d%7==S%7 && d%req==0)center.push_back(d);
                check(!center.empty(),"center slot empty");
            }else{
                bool small=(mask>>i)&1;
                int scale=small?7:7*q;
                Slot slot{i,0,scale,{}};
                for(int d:divisors[i])if(d<=S && d%req==0 && d%scale==0){
                    if(!slot.base)slot.base=d;
                    int incr=(d-slot.base)/scale;
                    if(!small || incr<=limit)slot.menu.push_back(incr);
                }
                check(!slot.menu.empty(),"slot empty");
                base+=slot.base;moment+=i*slot.base;
                (small?light:heavy).positions.push_back(slot);
            }
        }
        check(base+center.front()<=S,"insufficient slope");
        int n=(S-base-center.front())/7;
        heavy.build(n/q);
        light.build(min(n,2*limit));
        return true;
    }
    void emit(int t){
        int z=audit.accept(S,R,c);
        check(z==(S*R+6*(S%7)+7*t)%stride,"incorrect proposed moment");
        Coeff reflect=c;reverse(reflect.begin(),reflect.end());
        int other=audit.accept(S,(2*P-R-12)%P,reflect);
        check(other==(stride-z)%stride,"inconsistent reflection");
    }
    void join(int hs,int ls,int lm,int offset){
        int u=(offset+lm)%q;
        if(counts[u]==0)return;
        const BitRow& row=heavy.row(hs);
        auto& dst=pending[u];
        int d=(offset+lm)/q;
        bool recovered=false;
        for(int j=row.lo;j<=row.hi && counts[u];j++){
            int start=j*64+d;
            Word w=row.v[j];
            if(!w)continue;
            w&=dst.word_at(start);
            while(w){
                int bit=__builtin_ctzll(w);
                int t=(start+bit)*q+u;
                if((2*P-R-12)%P!=R || wanted(t)){
                    if(!recovered){light.recover(ls,lm,c);recovered=true;}
                    heavy.recover(hs,j*64+bit,c);
                    emit(t);
                }
                dst.erase(start+bit);counts[u]--;remain--;
                w&=w-1;
            }
        }
    }
    void run(){
        if(!setup())return;
        for(int d:center){
            if(d+base>S || remain==0)break;
            c[6]=d;
            int n=(S-base-d)/7;
            int offset=(moment+6*(d-S%7))/7;
            for(int ls=n%q;ls<=min(n,light.maxsum) && remain;ls+=q){
                int hs=(n-ls)/q;
                if(heavy.row(hs).hi<0)continue;
                const auto& row=light.row(ls);
                for(int j=row.lo;j<=row.hi && remain;j++){
                    Word w=row.v[j];
                    while(w && remain){
                        int lm=j*64+__builtin_ctzll(w);
                        join(hs,ls,lm,offset);
                        w&=w-1;
                    }
                }
            }
        }
    }
};
int main(){
    prepare_menus();
    FILE* plan=fopen("plan.tsv","r");
    check(plan!=nullptr,"plan.tsv missing");
    int s,r,q,m,b,reported,line=0;
    while(fscanf(plan,"%d%d%d%d%d%d",&s,&r,&q,&m,&b,&reported)==6){
        check(720000<=s && s<=M && M%s==0 && 0<=r && r<P,"plan row out of range");
        check(40<=q && q<=1200 && 0<m && m<8192 && 0<b && b<=1400,"unrecognized settings");
        int before=audit.left;
        Builder(s,r,q,m,b).run();
        line++;
        struct rusage stats;
        getrusage(RUSAGE_SELF,&stats);
        printf("%d S=%d R=%d q=%d new=%d expected=%d left=%d checks=%lld CPU=%.2f RSS=%ld\n",
               line,s,r,q,before-audit.left,reported,audit.left,audit.integerChecks,
               double(clock())/CLOCKS_PER_SEC,stats.ru_maxrss);
        fflush(stdout);
    }
    fclose(plan);
    audit.final_test();
}
