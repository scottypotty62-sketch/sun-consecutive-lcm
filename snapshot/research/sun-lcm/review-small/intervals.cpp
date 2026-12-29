// Separate verification of the periodic interval certificates for k=14..22.
// Parse the raw tables from stdin. No data from the supplied checking programs.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <vector>
#include <gmpxx.h>
using namespace std;
using I=uint64_t;
using Big=unsigned __int128;
using Seg=pair<I,I>; // [a,b)
using Bits=mpz_class;
void check(bool ok,const char* why){if(!ok)throw runtime_error(why);}
I asword(Big n){check(n<=numeric_limits<I>::max(),"too large");return I(n);}
I lcm_ok(I a,I b){return asword(Big(a/gcd(a,b))*b);}
int k; I P,M,order,NROW;
Big fac[23];
vector<pair<int,int>> powers;
map<I,vector<Seg>> output;
I progress=0,queries=0,support=0;
struct Menu{int pos;vector<int>x;};
struct DP{
 vector<Menu> menus;
 vector<vector<char>> known;
 vector<vector<Bits>> memo;
 vector<int> span,step;
 vector<char> last;
 vector<Bits> feas;
 int m,t;
 Bits zero;
 const Bits& rec(int j,int need){
    if(need>span[j]||need%step[j]!=0||!mpz_tstbit(feas[j].get_mpz_t(),need))return zero;
    if(known[j][need])return memo[j][need];
    known[j][need]=1;
    queries++;
    auto& dst=memo[j][need];
    auto& x=menus[j].x;
    auto p=menus[j].pos;
    if(j+1==m){
        if(binary_search(x.begin(),x.end(),need))mpz_setbit(dst.get_mpz_t(),p*need);
        return dst;
    }
    if(j+2==m){
       for(auto a:x){
          if(a>need)break;
          if(last[need-a])mpz_setbit(dst.get_mpz_t(),p*a+menus[j+1].pos*(need-a));
       }
       return dst;
    }
    Bits tmp;
    for(auto a:x){
        if(a>need)break;
        const Bits& y=rec(j+1,need-a);
        if(!mpz_sgn(y.get_mpz_t()))continue;
        mpz_mul_2exp(tmp.get_mpz_t(),y.get_mpz_t(),p*a);
        dst|=tmp;
    }
    return dst;
 }
 Bits answer(int sum){
    check(0<=sum&&sum<=20000,"sum out of permitted range");
    if(!sum)return 1;
    t=sum;
    m=menus.size();
    check(m>0,"empty nonzero group");
    // Reverse the conventional position order and change the tie order.
    sort(menus.begin(),menus.end(),[](const Menu&a,const Menu&b){
        if(a.x.size()==b.x.size())return a.pos>b.pos;
        return a.x.size()<b.x.size();});
    last.assign(sum+1,0);
    for(auto a:menus[m-1].x)last[a]=1;
    int origin=k;
    for(auto& item:menus)origin=min(origin,item.pos);
    for(auto& item:menus)item.pos-=origin;
    feas.assign(m+1,0);
    feas[m]=1;
    for(int j=m-1;j>=0;j--)for(auto v:menus[j].x)feas[j]|=(feas[j+1]<<v);
    span.assign(m+1,0);
    step.assign(m+1,0);
    for(int j=m-1;j>=0;--j){
        span[j]=span[j+1]+menus[j].x.back();
        step[j]=step[j+1];
        for(auto x:menus[j].x)step[j]=gcd(step[j],x);
        check(step[j]>0,"zero increment menu");
    }
    known.assign(m,vector<char>(sum+1));
    memo.assign(m,vector<Bits>(sum+1));
    auto bits=rec(0,t);
    check(bits>0,"no such moment");
    return bits<<(sum*origin);
 }
};
Bits all_blocks(const Bits& fine,const Bits& coarse,I r){
    check(r>0&&r<=500000,"excessive radix");
    vector<vector<int>> cuts(r);
    for(auto i=mpz_scan1(fine.get_mpz_t(),0);i!=~0UL;i=mpz_scan1(fine.get_mpz_t(),i+1))
       cuts[i%r].push_back(i/r);
    sort(cuts.begin(),cuts.end());
    cuts.erase(unique(cuts.begin(),cuts.end()),cuts.end());
    Bits result=-1,tmp;
    for(auto& cut:cuts){
        Bits shifted=0;
        for(int a:cut){
            mpz_mul_2exp(tmp.get_mpz_t(),coarse.get_mpz_t(),a);
            shifted|=tmp;
        }
        result&=shifted;
    }
    check(result>0,"no complete blocks");
    return result;
}
struct Slot{int pos; I m,b; Big cap;};
Bits support_of(int goal,const vector<Slot>& slots){
    DP layer;
    for(auto r:slots){
        vector<int> list;
        // Work directly with positive multiples of the baseline.
        for(I v=1;Big(r.m)*(v-1)<=Big(r.b)*goal;++v){
            Big a=Big(v)*r.m;
            if(r.cap%a==0){
                check(a%r.m==0&&a%r.b==0,"invalid multiplier");
                int inc=int((a-r.m)/r.b);
                list.push_back(inc);
            }
        }
        check(list[0]==0,"missing baseline");
        if(list.size()>1)layer.menus.push_back({r.pos,move(list)});
    }
    return layer.answer(goal);
}
void insert(I step,I start,I length){
    check(length>0&&length<=step,"bad residue length");
    I t=start%step;
    if(length>step-t){
       output[step].push_back({0,length-(step-t)});
       length=step-t;
    }
    output[step].push_back({t,t+length});
    progress++;
}
void parse(const vector<I>&r){
    check(!r.empty(),"blank");
    I period=(k<=18)?P:r[0],slope=r.back();
    check(period&&slope&&P%period==0&&M%slope==0,"invalid stride");
    I stride=asword(Big(period)*slope);
    I rad,top,lowmask,midmask=0;
    int sum[3]={};
    vector<I> starts;
    map<int,I> pins;
    if(k<=20){
       size_t n=k<=18?0:1;
       check(r.size()==n+5,"2-group row");
       starts.push_back(r[n]);
       rad=top=r[n+1];
       lowmask=r[n+2];
    }else{
       check(r.size()>=13,"short 3-group row");
       I coarse=period;
       for(int p:{11,13})if(r[p==11?2:3]){
          check(coarse%p==0,"bad split");
          coarse/=p;
       }
       check(r[1]<coarse,"base residue");
       for(I j=r[1];j<period;j+=coarse)if(
         (!r[2]||(r[2]&(I(1)<<((11-j%11)%11))))&&
         (!r[3]||(r[3]&(I(1)<<((13-j%13)%13))))
       )starts.push_back(j);
       rad=r[4];top=r[5];lowmask=r[6];midmask=r[7];
       sum[0]=r[8];sum[1]=r[9];sum[2]=r[10];
       check(13+2*r[11]==r.size(),"invalid pins");
       for(I j=12;j+1<r.size();j+=2){
          check(r[j]<I(k)&&r[j+1]>0,"invalid pin");
          pins[int(r[j])]=r[j+1];
       }
    }
    check(!starts.empty()&&rad&&top&&top%rad==0,"bad row");
    check(!(lowmask&midmask)&&(lowmask|midmask)<(1ULL<<k),"bad masks");
    vector<Slot> slots[3];
    Big mass=0,moment=0;
    for(int i=0;i<k;i++){
        Big maxval=fac[i]*fac[k-1-i];
        Big need=1;
        // A prime may matter if a multiple of its largest power occurs
        // at this site in a selected residue. Enumerate that period.
        for(auto [p,q]:powers){
            bool possible=false;
            for(int t=0;t<q&&!possible;t++)for(auto r0:starts){
                if((r0+period*t+i)%q==0){possible=true;break;}
            }
            if(!possible)continue;
            Big b=maxval;
            while(b%p==0){need*=p;b/=p;}
        }
        int group=(lowmask>>i&1)?0:(midmask>>i&1)?1:2;
        I scale=(group==0)?1:(group==1)?rad:top;
        I m=lcm_ok(asword(need),scale);
        if(pins.count(i)){
            check(pins.at(i)%asword(need)==0,"invalid tightening");
            m=lcm_ok(m,pins.at(i));
        }
        check(m>0&&maxval%m==0,"invalid baseline");
        slots[group].push_back({i,m,scale,maxval});
        mass+=m;
        moment+=Big(i)*m;
    }
    check(mass<=slope,"bad mass");
    if(k<=20){
        I remaining=slope-I(mass);
        I off=r[r.size()-2];
        sum[0]=int(remaining%rad+rad*off);
        sum[2]=int(remaining/rad-off);
    }
    for(int i=0;i<3;i++)check(sum[i]>=0&&sum[i]<20000,"sum");
    check(mass+sum[0]+Big(rad)*sum[1]+Big(top)*sum[2]==slope,"slope mismatch");
    Bits b=support_of(sum[0],slots[0]);
    if(!slots[1].empty()){
        b=all_blocks(b,support_of(sum[1],slots[1]),rad);
        rad=top/rad;
    }else check(sum[1]==0&&rad==top,"bad empty middle group");
    b=all_blocks(b,support_of(sum[2],slots[2]),rad);
    vector<Seg> runs;
    for(auto a=mpz_scan1(b.get_mpz_t(),0);a!=~0UL;){
        auto e=mpz_scan0(b.get_mpz_t(),a);
        check(e>a,"negative bits");
        runs.push_back({a,e});
        a=mpz_scan1(b.get_mpz_t(),e);
    }
    if(k>=21){
        stable_sort(runs.begin(),runs.end(),[](auto a,auto b){return a.second-a.first>b.second-b.first;});
        if(runs.size()>2)runs.resize(2);
    }
    for(auto [a,e]:runs){
        I length=asword(Big(e-a)*top);
        if(k<21&&length<min(slope/100,k<=15?slope:I(20000)))continue;
        I T=asword(moment+Big(a)*top);
        check(T>0&&Big(T)+length<=Big(k-1)*slope,"bad moment range");
        for(auto r0:starts){
            check(r0<period,"bad start");
            I first=asword(Big(r0)*slope+T);
            insert(stride,first,length);
            I last=(first+length-1)%stride;
            insert(stride,last?stride-last:0,length);
        }
    }
}
int main(){
    check(bool(cin>>k>>P>>M)&&k>=14&&k<=22,"header");
    order=asword(Big(P)*M);
    for(int p=2;p<k;p++){
        int z=2;while(z<p&&p%z)z++;
        if(z!=p)continue;
        int q=p;while(q*p<=k)q*=p;
        powers.push_back({p,q});
    }
    fac[0]=1;
    for(int i=1;i<=k;i++)fac[i]=i*fac[i-1];
    string line;getline(cin,line);
    auto start=clock();
    while(getline(cin,line)){
        if(line.empty())continue;
        istringstream in(line);
        vector<I> r;I v;while(in>>v)r.push_back(v);
        if(r.empty())continue;
        parse(r);
        NROW++;
        if(NROW%1000==0)cerr<<k<<" "<<NROW<<" rows after "<<double(clock()-start)/CLOCKS_PER_SEC<<"s\n";
    }
    I count=0;
    for(auto& [D,segments]:output){
        sort(segments.begin(),segments.end());
        I lo=segments.front().first,hi=segments.front().second;
        for(auto [l,h]:segments){
            if(l>hi){
                cout<<D<<" "<<lo<<" "<<hi<<"\n";
                count++;
                lo=l;
            }
            hi=max(hi,h);
        }
        cout<<D<<" "<<lo<<" "<<hi<<"\n";count++;
    }
    cerr<<k<<" "<<NROW<<" rows "<<progress<<" progressions "<<count<<" merged runs "<<queries<<" memo states after "<<double(clock()-start)/CLOCKS_PER_SEC<<"s\n";
}
