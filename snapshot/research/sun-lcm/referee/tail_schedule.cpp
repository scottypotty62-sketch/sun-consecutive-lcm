// Independent exact cyclic proof and finite parameter verification. C++17 and GNU MP.
// Input from net_rows.py. No dependency on the original checker or its choice of schedule.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <vector>
#include <gmpxx.h>
#ifdef NDEBUG
#error "Use assertions"
#endif
using namespace std;
using Z=mpz_class;
using T=unsigned __int128;
using L=uint64_t;
using I=unsigned;
static_assert(sizeof(unsigned long)>=8);
Z power(const Z& a,I e){
    Z x;mpz_pow_ui(x.get_mpz_t(),a.get_mpz_t(),e);return x;
}
Z binomial(I n,I r){
    Z x;mpz_bin_uiui(x.get_mpz_t(),n,r);return x;
}
Z upperroot(const Z& n,I d) {
    assert(n>=1 && d>0);
    Z x;
    if(!mpz_root(x.get_mpz_t(),n.get_mpz_t(),d)) x++;
    assert(power(x,d)>=n);
    return x;
}
I bits(const Z& n) {
    assert(n>0);return mpz_sizeinbase(n.get_mpz_t(),2);
}
struct Cell{T lo=0,hi=0;};
struct Gap {
    I X,a,b,expo;
    vector<pair<I,I>> fs;
    vector<Cell> cell;
    void add(I ix,T n) {
        if(ix<fs.size()) {
            auto [p,e]=fs[ix];
            for(I j=0;j<=e && n<(T(1)<<b);j++){
                add(ix+1,n);
                n*=p;  // n previously below 2^95 and p<64
            }
            return;
        }
        if(n<(T(1)<<a))return;
        L hi=L(n>>64);
        I len=hi?128-__builtin_clzll(hi):64-__builtin_clzll(L(n));
        assert(a<len && len<=b);
        T m=n<<(b-len);   // exact normalized divisor in [2^(b-1),2^b)
        I width=b-1-expo;
        I index=(m-(T(1)<<(b-1)))>>width;
        Cell& c=cell.at(index);
        if(!c.lo||m<c.lo)c.lo=m;
        if(m>c.hi)c.hi=m;
    }
    void verify(){
        assert(X>1&&X<(1U<<20)&&a<b&&b<=95);
        expo=0;while((1U<<expo)<X)expo++;
        assert(expo<b);cell.resize(1U<<expo);
        add(0,1);
        T first=0,last=0;
        for(auto c:cell) if(c.lo){
            // Bound every internal ratio by the exact extremes. Products below 2^116.
            assert((X+1)*c.lo>=X*c.hi);
            if(last)assert((X+1)*last>=X*c.lo);
            else first=c.lo;
            last=c.hi;
        }
        assert(last && (X+1)*last>=2*X*first);
    }
};
struct Net{
    I key;
    L X;
    Z U,V,need;
};
vector<Net> read_all(){
    vector<Net> all;
    string mode;
    I key=0;
    while(cin>>mode){
        L X;
        Z U,V,need;
        cin>>X;
        assert(1<X&&X<(L(1)<<50));
        if(mode=="cyclic"){
            Gap gap;gap.X=X;
            I n;cin>>gap.a>>gap.b>>n;
            Z F=1;
            for(I i=0;i<n;i++){
                I p,e;cin>>p>>e;
                assert(p>=3&&p%2==1&&p<64&&e>0&&e<64);
                gap.fs.emplace_back(p,e);F*=power(p,e);
            }
            gap.verify();
            U=1+((F-1)>>gap.a);V=Z(1)<<gap.b;
            need=F<<(gap.b-gap.a);
            all.push_back({key,X,V,2*U,need});
        }else{
            assert(mode=="ratio");
            cin>>U>>V;need=U*V;
        }
        assert(U>0&&V>0&&need>0);
        all.push_back({key,X,U,V,need});
        ++key;
    }
    assert(key==105);
    cout<<"Verified "<<key<<" entries including "<<all.size()-key<<" exact cyclic tests."<<endl;
    sort(all.begin(),all.end(),[](const Net& a,const Net& b){return a.X>b.X;});
    return all;
}
vector<Z> rank_bounds(I k, const Z& M, I L, I s, I pi, const vector<I>& ps){
    Z E=1;
    for(I p:ps) for(I q=p;q<k;q*=p) if(k%q)
        for(I x=q+(k%q);x<L;x+=q)E*=p;
    Z trivial=M/binomial(k-1,L-1);
    assert(s+pi<=L);
    I small=L-pi-s+1;
    vector<Z> bounds;
    // Uniform bound if possible, otherwise take a root at each rank.
    Z all=power(k,8);
    if(k>=160 && power(all,small)>=E) {
        Z v=M/all;
        return vector<Z>(s,max(v,trivial));
    }
    for(I j=0;j<s;j++){
        Z defect=max(Z(k),upperroot(E,L-pi-j));
        Z v=M/defect;
        bounds.push_back(max(v,trivial));
    }
    return bounds;
}
int main() {
    auto nets=read_all();
    constexpr I LIMIT=4095;
    vector<Z> periods(LIMIT+1,1);
    vector<I> primes;
    Z M=1;
    vector<bool> composite(LIMIT+1);
    L updates=0,schedules=0;
    I longest=0,tight=0;
    set<I> used;
    for(I k=2;k<=LIMIT;k++) {
        if(!composite[k])for(I j=k+k;j<=LIMIT;j+=k)composite[j]=true;
        const I K=k-1;
        if(K>=2&&!composite[K])primes.push_back(K);
        periods[k]=lcm(periods[K],Z(k));
        M*=K;
        if(k<50)continue;
        const I H=k/2,pi=primes.size(),L=39*k/100,s=max(3U,k/18),g=(k==53?3:2);
        const Z G=M/(periods[H]/gcd(periods[H],Z(k))),W=periods[K];
        assert(M%G==0 && G%W==0);
        const I m=4;
        Z T=1;
        for(I j=0;j<m;j++){
            assert(G%(W*T)==0);
            Z pool=G/(W*T);
            I radix=(j+1==m?K:H);
            if(j+1<m)while(radix>=2&&pool%radix!=0)--radix;
            assert(radix>=2 && radix<k && (j+1==m||2*radix-1<k));
            T*=radix;
        }
        assert(H>=m+pi+2*s && k+1>=pi+2*s+2*m+g+2);
        const I J=(k+1-pi-2*s-2*m-g)/2;
        I B=1,t=0;
        while(B<k){B*=2;t++;}
        if(B==k)B*=2;
        assert(k<B&&B<=2*k&&H>1+B/32&&B%32==0);
        I h=H-1-B/32;
        // Verify the site index bound by both endpoints, doubled to handle ties.
        assert(2*h<=k-B/16-1 && 2*(K-h)+1>=k+B/16+1);
        Z two=M/binomial(K,h),odd=M>>mpz_scan1(M.get_mpz_t(),0);
        Z start=32*31*(k+3*T+max(two,odd)+pi*sqrt(M));
        const Z Sstar=periods[31]*(1+(start-1)/periods[31]);
        assert(Sstar<=M && Sstar>=start && Sstar-start<periods[31]);
        Z terminal=T-2;
        terminal/=2*k;
        assert(terminal>=1);
        for(I q=1;q<=31;q++){
            I d=1;
            while(d*2<=q)d*=2;
            assert(Sstar%q==0&&Sstar%d==0&&31*d>=16*q);
            assert(20*(93+6*k+1)<186*k); // 1/(2k)+1/31+1/(186k) < 1/20
        }
        auto low=rank_bounds(k,M,L,s,pi,primes);
        Z mid=M/binomial(K,H);
        vector<const Net*> ok;
        for(auto& n:nets)if(G%(n.need<<t)==0)ok.push_back(&n);
        for(I d:{1,2,4,8,16}) {
            Z A=Sstar/d;
            I j=0;
            while(A>terminal) {
                assert(j<s+J);
                bool outer=j<s;
                const I f=outer?(j+1<s?16:(4*k+g-1)/g):2;
                const Z& D=outer?low[j]:mid;
                const Net* best=nullptr;
                for(auto n:ok) {
                    if(outer){
                        if(n->X<60*(f-1)||A<32*n->V)continue;
                    }else{
                        if(n->X*(g+2*(j-s))<16*k||A<16*n->V)continue;
                    }
                    if((f-1)*A<2*n->X||A*n->U>D)continue;
                    best=n;break;
                }
                if(!best){cerr<<"No valid step at "<<k<<","<<d<<","<<j<<endl;return 1;}
                used.insert(best->key);
                A*=f;A/=best->X;
                updates++;j++;
            }
            longest=max(longest,j);
            schedules++;
            tight+=I(j==s+J);
        }
        if(k==50||k==159||k==511||k==1023||k==2047||k==4095)
          cout<<"through "<<k<<" schedules "<<schedules<<" updates "<<updates<<" longest "<<longest<<" exhausting all pairs "<<tight<<endl;
    }
    assert(schedules==5*(LIMIT-49));
    cout<<"PASS, "<<used.size()<<" of 105 nets used."<<endl;
}
