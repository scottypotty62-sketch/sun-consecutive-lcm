// Independent sumset calculations for the small lengths k=10,11,12,13.
// g++ -std=c++17 -O3 -Wall -Wextra direct.cpp -lgmpxx -lgmp -o direct
#include <algorithm>
#include <functional>
#include <cmath>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#include <gmpxx.h>
using namespace std;
using Bits=mpz_class;
using i64=int64_t;
void check(bool x,const char* why){if(!x)throw runtime_error(why);}
using Menu=pair<int,vector<int>>;
using Poly=vector<Bits>;
constexpr unsigned long endbits=~0UL;
Poly moments(vector<Menu> group,int M){
    // Bivariate Boolean generating function, truncated in total degree.
    vector<Bits> a(M+1);a[0]=1;
    int bound=0;
    sort(group.begin(),group.end(),[](const Menu& l,const Menu&r){
        return l.second.size()<r.second.size();});
    for(auto& [i,menu]:group){
        vector<Bits> b(M+1);
        for(int v:menu){
            if(v>M)break;
            for(int u=0;u<=min(bound,M-v);u++)
                if(a[u]!=0)b[u+v]|=(a[u]<<(v*i));
        }
        bound=min(bound+menu.back(),M);
        a.swap(b);
    }
    return a;
}
int f(int i){return i<=1?1:i*f(i-1);}
struct Test{
    int k,P,M,N;
    vector<int> caps;
    vector<vector<int>> divisors;
    vector<vector<int>> must;
    vector<uint64_t> covered;
    i64 clauses=0;
    Test(int n):k(n),P(k<=11?60:120),
        M(k==10?7560:k==11?32400:k==12?1080000:12960000),N(P*M),
        caps(k),divisors(k),must(P,vector<int>(k,1)),covered((N/2+64)/64){
        for(int i=0;i<k;i++){
            int cap=caps[i]=f(i)*f(k-1-i);
            for(int d=1;d<=cap/d;d++)if(cap%d==0){
                divisors[i].push_back(d);
                if(d*d<cap)divisors[i].push_back(cap/d);
            }
            sort(divisors[i].begin(),divisors[i].end());
            for(int p:{2,3,5,7,11})if(p<k){
                int q=p,pp=1;
                while(q*p<=k)q*=p;
                while((cap/pp)%p==0)pp*=p;
                for(int R=0;R<P;R++)if((R+i)%gcd(P,q)==0)must[R][i]*=pp;
            }
        }
    }
    void fill(i64 z,int d){
        // Mark both z and -z via the representative of their orbit.
        ++clauses;
        for(i64 u=z%d;u<N;u+=d){
            int p=min(u,N-u);
            covered[p>>6]|=uint64_t(1)<<(p&63);
        }
    }
    void finish() const{
        for(int j=0;j<=N/2;j++)
            if(!(covered[j>>6]>>(j&63)&1)){
                cerr<<"missing "<<j<<" and "<<N-j<<endl;
                throw runtime_error("incomplete cover");
            }
        cout<<"k="<<k<<" complete on "<<N<<" residues, "<<clauses
            <<" moment values before reflection and lifting. CPU "<<double(clock())/CLOCKS_PER_SEC<<endl;
    }
    void split7(){
        // Every possible coefficient in an outer position is a multiple of 7.
        // Enumerate only the remaining 4 (k=10) or 3 (k=11) inner coefficients.
        for(int R=0;R<P;R++){
            if(R>(2*P-R-k+1)%P)continue;
            int rem=M-accumulate(must[R].begin(),must[R].end(),0);
            if(rem<0)continue;
            int t0=0;
            vector<Menu> outer,inner;
            for(int i=0;i<k;i++){
                int m=must[R][i];
                t0+=i*m;
                int step=caps[i]%7==0?7:1;
                check(m%step==0,"missing compulsory seven");
                vector<int> v;
                for(int d:divisors[i])
                    if(d%m==0&&d-m<=rem)v.push_back((d-m)/step);
                check(!v.empty()&&v.front()==0,"bad menu");
                (step==7?outer:inner).emplace_back(i,move(v));
            }
            auto H=moments(outer,rem/7);
            Poly support(7);
            function<void(size_t,int,int)> join=[&](size_t j,int need,int offset){
                if(j==inner.size()){
                    if(need%7==0)support[offset%7]|=(H[need/7]<<(offset/7));
                    return;
                }
                auto& [i,vals]=inner[j];
                for(int x:vals){
                    if(x>need)break;
                    join(j+1,need-x,offset+i*x);
                }
            };
            join(0,rem,0);
            for(int a=0;a<7;a++){
                auto B=support[a].get_mpz_t();
                for(auto w=mpz_scan1(B,0);w!=endbits;w=mpz_scan1(B,w+1)){
                    i64 T=t0+a+7*i64(w);
                    check(0<T&&T<i64(k-1)*M,"bad moment");
                    fill(i64(R)*M+T,N);
                }
            }
        }
    }
    int pick12(int S,int R,int q)const{
        // Reproduce only the choice of five low positions, a speed heuristic.
        vector<pair<double,int>> choices;
        for(int i=0;i<k;i++){
            int m=must[R][i],h=0,all=0,first=0;
            for(int v:divisors[i])if(v%m==0){
                all++;
                if(v%q==0){h++;if(!first)first=v;}
            }
            double eff=h?all/pow(double(h),0.3)+200.0*(first-m)/S+
                max(0.,2000.0*(first-m)/S-45.):1e12;
            choices.push_back({eff,i});
        }
        sort(choices.rbegin(),choices.rend());
        int mask=0;
        for(int a=0;a<5;a++)mask|=1<<choices[a].second;
        return mask;
    }
    void mixed(int S,int R,int q,int mask,int cutoff){
        check((k==12||k==13)&&S>0&&S<=M&&M%S==0&&R>=0&&R<P,"row settings");
        check(q>0&&q<=1200&&cutoff>0&&cutoff<=1400&&0<mask&&mask<(1<<k),"menu settings");
        int step=k==12?1:7;
        int base=0,t0=0,ls=0,hs=0;
        vector<Menu> light,heavy;
        vector<int> centers;
        if(k==12)centers.push_back(0);
        for(int i=0;i<k;i++){
            int need=must[R][i];
            bool small=mask>>i&1;
            int unit=small?step:step*q;
            vector<int> menu;
            int b=0;
            for(int v:divisors[i])if(v%need==0&&v<=S){
                if(k==13&&i==6){
                    if(v%7==S%7)centers.push_back(v);
                    continue;
                }
                if(v%unit)continue;
                if(!b)b=v;
                int extra=(v-b)/unit;
                if(small&&k==13&&extra>cutoff)break;
                if(small&&k==12&&v>max(1700,need))break;
                menu.push_back(extra);
            }
            if(k==13&&i==6)continue;
            if(menu.empty())return;
            check(menu.front()==0,"invalid menu");
            base+=b;t0+=b*i;
            if(small)ls+=menu.back();else hs+=menu.back();
            (small?light:heavy).emplace_back(i,move(menu));
        }
        if(centers.empty()||base+centers.front()>S)return;
        int avail=(S-base-centers.front())/step;
        if(k==13)ls=min(ls,2*cutoff);
        ls=min(ls,avail);hs=min(hs,avail/q);
        check(hs<=4000&&ls<=9000,"oversized DP");
        auto H=moments(heavy,hs);
        auto L=moments(light,ls);
        // At each fixed residue mod q store all possible quotients of the
        // extra moment. For k=13 the center is handled before multiplication by 7.
        int center0=centers.front();
        Poly reachable(q);
        for(int d:centers){
            if(base+d>S)break;
            check((S-base-d)%step==0,"invalid center");
            int rem=(S-base-d)/step;
            int delta=(d-center0)*6/step;
            for(int l=rem%q;l<=min(rem,ls);l+=q){
                int h=(rem-l)/q;
                if(h<0||h>hs||H[h]==0||L[l]==0)continue;
                check(base+d+step*(l+q*h)==S,"mass");
                for(auto b=mpz_scan1(L[l].get_mpz_t(),0);b!=endbits;b=mpz_scan1(L[l].get_mpz_t(),b+1)){
                    int u=delta+int(b);
                    reachable[u%q]|=H[h]<<(u/q);
                }
            }
        }
        for(int a=0;a<q;a++){
            auto B=reachable[a].get_mpz_t();
            for(auto w=mpz_scan1(B,0);w!=endbits;w=mpz_scan1(B,w+1)){
                i64 T=t0+6*center0+step*(a+q*i64(w));
                check(0<T&&T<i64(k-1)*S,"moment");
                fill(i64(R)*S+T,P*S);
            }
        }
    }
    void run12(){
        for(int q:{168,126})for(int s:{360000,270000,216000,180000,135000}){
            for(int r=0;r<P;r++)if(r<=(2*P-11-r)%P)mixed(s,r,q,pick12(s,r,q),1);
            cout<<"s="<<s<<" q="<<q<<" moments="<<clauses<<" CPU "<<double(clock())/CLOCKS_PER_SEC<<endl;
        }
    }
    void run13(istream& in){
        int s,r,q,m,b,report,n=0;
        while(in>>s>>r>>q>>m>>b>>report){
            mixed(s,r,q,m,b);
            if(++n%10==0)cout<<"row="<<n<<" moments="<<clauses<<" CPU "<<double(clock())/CLOCKS_PER_SEC<<endl;
        }
        check(n==359,"plan length");
    }
};
int main(int argc,char**argv){
    check(argc==2,"usage direct k");
    int k=stoi(argv[1]);
    check(10<=k&&k<=13,"bad k");
    Test t(k);
    if(k<12)t.split7();
    else if(k==12)t.run12();
    else t.run13(cin);
    t.finish();
}
