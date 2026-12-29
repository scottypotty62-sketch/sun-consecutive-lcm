// Length 13 candidate search. Only the fixed period and parameters in main
// have been tested. Positive witnesses are checked separately in Python and Lean.
#include <map>
#include <vector>
#include <set>
#include <tuple>
#include <memory>
#include <numeric>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cassert>
#include <ctime>
extern "C" double log2(double);
using std::vector;
using std::pair;

using u64=uint64_t;
using u128=unsigned __int128;

void test(bool v, const char* msg) { if (!v) {fprintf(stderr,"ERROR %s\n",msg); abort();} }
inline u64 to64(u128 v) { test(v<=UINT64_MAX,"u64 overflow"); return u64(v); }
inline int small(u128 v) { test(v<=(unsigned)INT32_MAX,"index overflow"); return int(v); }
struct Factor {
    int site;
    vector<int> values;
};
struct Used { int lo=0,hi=0; };
struct Matrix {
    int pitch=0;
    size_t cap=0;
    std::unique_ptr<u64[]> storage;
    vector<Used> bound;
    void reset(int rows, int width) {
        pitch=width;
        size_t need=size_t(rows)*width;
        test(need<=3500000,"matrix resource guard");
        if(need>cap) {
            cap=need+need/8;
            storage.reset(new u64[cap]);
        }
        bound.assign(rows,{});
    }
    u64* row(int s) {return storage.get()+size_t(s)*pitch;}
    void combine(int s, Matrix& from, int f, int offset) {
        const Used src=from.bound[f];
        if(src.hi==0) return;
        const int a=src.lo+(offset>>6),m=src.hi-src.lo,cut=offset&63;
        const int b=a+m+(cut!=0);
        assert(a>=0 && b<=pitch);
        Used& dest=bound[s];
        u64* __restrict__ out=row(s);
        const u64* __restrict__ in=from.row(f)+src.lo;
        if(dest.hi==0){
            std::fill(out+a,out+b,u64(0));
            dest={a,b};
        } else {
            if(a<dest.lo) {std::fill(out+a,out+dest.lo,u64(0));dest.lo=a;}
            if(b>dest.hi) {std::fill(out+dest.hi,out+b,u64(0));dest.hi=b;}
        }
        out+=a;
        if(cut==0) {
            for(int j=0;j<m;++j) out[j]|=in[j];
        } else {
            out[0]|=in[0]<<cut;
            for(int j=1;j<m;++j) out[j]|=(in[j]<<cut)|(in[j-1]>>(64-cut));
            out[m]|=in[m-1]>>(64-cut);
        }
    }
};
vector<int> decode(const u64 *x,int lo,int hi,int origin=0) {
    vector<int> ans;
    for(int j=lo;j<hi;++j){
        u64 mask=x[j];
        while(mask){
            ans.push_back(origin+64*j+__builtin_ctzll(mask));
            mask&=mask-1;
        }
    }
    return ans;
}
struct Families {
    Matrix A,B;
    // A factor need not include zero here. All allowed coefficients are nonnegative.
    std::map<int,vector<int>> run(vector<Factor> factors,std::set<int> needed){
        std::map<int,vector<int>> out;
        if(needed.empty())return out;
        int t=*needed.rbegin();
        test(*needed.begin()>=0&&t<12000,"unsupported target range");
        factors.erase(std::remove_if(factors.begin(),factors.end(),[](auto&f){return f.values.size()==1&&f.values.front()==0;}),factors.end());
        int n=factors.size(),right=0;
        for(auto& f:factors)right=std::max(f.site,right);
        if(n==0){if(needed.count(0))out[0]={0};return out;}
        std::stable_sort(factors.begin(),factors.end(),[](auto& a,auto& b){return a.values.size()<b.values.size();});
        vector<Factor> seq(n);
        int a=0,b=n-1;
        for(int i=0;i<n;i++){seq[i%2==0?b--:a++]=std::move(factors.back());factors.pop_back();}
        vector<vector<char>> ok(n+1,vector<char>(t+1));
        vector<vector<int>> sup(n+1);
        sup[n]={needed.begin(),needed.end()};
        for(int v:needed)ok[n][v]=1;
        for(int j=n-1;j>0;--j){
            for(int v:sup[j+1]){
                for(int x:seq[j].values){
                    if(x>v)break;
                    ok[j][v-x]=1;
                }
            }
            for(int v=0;v<=t;++v)if(ok[j][v])sup[j].push_back(v);
        }
        int pitch=1+n+right*t/64;
        A.reset(t+1,pitch);B.reset(t+1,pitch);
        A.row(0)[0]=1;A.bound[0]={0,1};
        Matrix *curr=&A,*next=&B;
        vector<int> active{0};
        for(int j=0;j<n;++j){
            const int weight=seq[j].site;
            const auto& opt=seq[j].values;
            std::fill(next->bound.begin(),next->bound.end(),Used{});
            if(active.size()<=sup[j+1].size()) {
                for(int s:active)for(int x:opt){
                    if(x>t-s)break;
                    if(ok[j+1][s+x])next->combine(s+x,*curr,s,x*weight);
                }
            } else {
                for(int s:sup[j+1])for(int x:opt){
                    if(x>s)break;
                    next->combine(s,*curr,s-x,x*weight);
                }
            }
            std::swap(curr,next);active.clear();
            for(int s:sup[j+1])if(curr->bound[s].hi>0)active.push_back(s);
            if(active.empty())return out;
        }
        for(int x:active){
            Used b=curr->bound[x];
            out[x]=decode(curr->row(x),b.lo,b.hi);
            test(out[x].back()<=right*x,"support outside range");
        }
        return out;
    }
};
int H(int p,int k) {int v=1;while(v*p<=k)v*=p;return v;}
int portion(int p,int n) {int v=1;while(n%p==0){v*=p;n/=p;}return v;}

using namespace std;
struct Input {
  int T,inv,cap[13];vector<int> dv[13];
  explicit Input(int t):T(t){
    test(T%7!=0,"coprime period");
    for(long long i=1;;i+=T)if(i%7==0){inv=(int)(i/7);break;}
    for(int i=0;i<=12;++i){
       int n=1;
       for(int j=0;j<=12;++j)if(i!=j)n*=abs(i-j);
       cap[i]=n;
       for(int v=1;v<=n/v;++v)if(n%v==0){dv[i].push_back(v);if(v*v!=n)dv[i].push_back(n/v);}
       sort(dv[i].begin(),dv[i].end());
    }
  }
};
struct Legal {
 int p,r,s,offset[13],budget;
 vector<int> vals[13];
 bool init(Input&data,int pp,int rr,int ss){
    p=pp;r=rr;s=ss;
    test(p>0&&r>=0&&r<p&&s>0&&data.T%(p*s)==0&&p%7,"start");
    int B=0;
    for(int i=0;i<13;i++){
       int d=1;
       for(int prime:{2,3,5,7,11})if((r+i)%gcd(p,H(prime,13))==0)d*=portion(prime,data.cap[i]);
       offset[i]=d;
       if(i==6){
         d=0;
         for(int c:data.dv[i])if(c%offset[i]==0&&c%7==s%7){d=c;break;}
         if(!d)return false;
       }
       if(d>s-B)return false;
       B+=d;
    }
    budget=(s-B)/7;
    test((s-B)%7==0,"budget");
    if(budget<10)return false;
    int count=0,g=0;
    for(int i=0;i<13;i++){
       auto& v=vals[i];v.clear();
       for(int c:data.dv[i])if(c%offset[i]==0&&(i!=6||c%7==s%7)){
         if(!v.empty()&&c-v.front()>7*budget)break;
         v.push_back(c);
         g=gcd(g,(c-v.front())/7);
       }
       count+=v.size()>1;
    }
    return count>=3&&g&&budget%g==0;
 }
};
struct Pick {
 int mask;double score;
 bool operator<(const Pick&b) const{return score!=b.score?score>b.score:mask<b.mask;}
};
struct Menu {
 int b=0;vector<int> ys;double score;
};
struct Grid {
  Legal& L;int q,limit;
  Menu opts[2][13];
  Grid(Legal& l,int scale,int lim,int penalty=5):L(l),q(scale),limit(lim){
    for(int i=0;i<13;i++){
       auto& a=opts[0][i];auto& b=opts[1][i];
       auto& v=L.vals[i];
       a.b=v.front();a.ys.clear();b.ys.clear();
       for(int c:v)if((c-v.front())/7<=limit)a.ys.push_back((c-v.front())/7);
       a.score=log2(a.ys.size());
       int n[1024]={},base[1024];
       for(int c:v){
         int j=((c-v.front())/7)%q;
         if(n[j]++==0)base[j]=c;
       }
       int pick=-1;double best=-1e10;
       for(int j=0;j<q;j++)if(n[j]){
         double s=log2(n[j])-double(penalty)*(base[j]-v.front())/(7*L.budget);
         if(s>best){best=s;pick=j;}
       }
       b.b=base[pick];
       for(int c:v)if((c-b.b)%(q*7)==0)b.ys.push_back((c-b.b)/(q*7));
       b.score=log2(b.ys.size());
    }
  }
  vector<Pick> rank(int nlow,int count){
    vector<Pick> best;
    int active=0;
    for(int i=0;i<13;i++)if(opts[0][i].ys.size()>1)active|=1<<i;
    int n=min(nlow,__builtin_popcount(active)-2);if(n<1)return best;
    double highbound=2*log2(q)+6;
    for(int m=active;m>0;m=(m-1)&active){
      if(__builtin_popcount(m)!=n)continue;
      double low=0,hi=0;int b=0;
      for(int i=0;i<13;++i){
        bool l=(m>>i)&1;
        auto& a=opts[!l][i];
        if(l)low+=a.score;else hi+=a.score;
        b+=a.b;
      }
      if(b>=L.s)continue;
      double t=1+(L.s-b)/(q*7);
      double score=min(low,highbound)+min(hi,2*log2(t)+6)+1.6*log2(t);
      best.push_back({m,score});
    }
    int use=min(count,(int)best.size());
    partial_sort(best.begin(),best.begin()+use,best.end());best.resize(use);return best;
  }
};
struct Plan {
 int p,r,s,q,lim,mask;
 int base[13],w,b,t,off,d,h,rank;
 double score;
 bool operator<(const Plan&z)const{
   if(score!=z.score)return score>z.score;
   return tie(p,r,s,q,lim,mask)<tie(z.p,z.r,z.s,z.q,z.lim,z.mask);
 }
 Plan(Input& a,Grid&g,Pick m,int ord):p(g.L.p),r(g.L.r),s(g.L.s),q(g.q),lim(g.limit),mask(m.mask),rank(ord){
   b=w=0;
   for(int i=0;i<13;i++){
      auto&u=g.opts[1-((mask>>i)&1)][i];
      base[i]=u.b;b+=u.b;w+=u.b*i;
   }
   test(s>=b&&(s-b)%7==0,"base");
   t=(s-b)/7;h=t/q;d=a.T/(s*p);
   off=(1LL*s*r+w)*a.inv%(s*p);
   score=m.score-3.7*log2(1.0+h)-1.15*log2(q)-0.3*rank+0.5*log2(double(d));
 }
};
struct Col {
 vector<u64> words;
 int count=0;
 void init(int len){words.assign(len/64+5,0);count=0;}
 void add(int i){
   u64 u=1ULL<<(i%64);u64& v=words[i/64];
   if(!(u&v)){v|=u;++count;}
 }
};
struct Board {
 int T,gaps;
 vector<u64> raw;
 Board(int t):T(t),gaps(t),raw(T/64+8,~0ULL){}
 void erase(int v){
    u64& w=raw[v/64];u64 b=1ULL<<(v%64);
    if(w&b){--gaps;w^=b;}
 }
 int orbit(int offset,int z,int D){
    int before=gaps;int a=z+offset;a%=D;
    for(int v=a;v<T;v+=D){erase(v);erase(v?T-v:0);}
    return before-gaps;
 }
 int loc(const Plan&x,vector<Col>&cols,int goal){
    int q=x.q,D=x.s*x.p,L=12*x.t+1;
    int width=(L+63)/64;
    vector<u64> bits(width);
    for(int j=x.off;j<T;j+=D){
      int a=j;
      for(int k=0;k<width;++k){
        if(a>=T)a-=T;
        int h=a/64,r=a%64;
        u64 z=raw[h]>>r;if(r)z|=raw[h+1]<<(64-r);
        if(a+64>T)z=(z&((1ULL<<(T-a))-1))|(raw[0]<<(T-a));
        bits[k]|=z;a+=64;
      }
    }
    if(L%64)bits.back()&=(1ULL<<(L%64))-1;
    int num=0;for(auto v:bits)num+=__builtin_popcountll(v);
    if(num<goal)return 0;
    cols.resize(q);
    for(auto&c:cols)c.init(L/q+1);
    int best=0;
    for(int n=0;n<width;n++){
       for(u64 v=bits[n];v;v&=v-1){
         int i=n*64+__builtin_ctzll(v);
         auto&c=cols[i%q];
         c.add(i/q);best=max(best,c.count);
       }
    }
    return best;
 }
 bool covers(int v){return !(raw[v/64]>>(v%64)&1);}
 void show(){
    int bad=0;
    for(int v=0;v<T;++v)if(!covers(v)){
       if(bad++<8)fprintf(stderr,"missing %d\n",v);
    }
    test(bad==gaps,"count mismatch");
 }
};

struct Solver {
 Input a;Board board;Families polys;
 vector<Plan> all;
 long long dp=0,bits=0,queries=0,work=0;
 int used=0,slices=0,shifts=0,replicas=0,actual=0;
 explicit Solver(int t):a(t),board(t){}
 void build(int m,int goal,int lim,int count,int maxD,int hard=0){
  int T=a.T; Legal L;
  for(int p:{360,120,180,90,60,30}){
    for(int d=1;d<=maxD;++d){
      if(T%(p*d)||gcd(360/p,d)!=1)continue;
      int S=T/(p*d);if(S<2000)continue;
      for(int r=0;r<p;++r)if(r<=(2*p-r-12)%p){
        if(hard&&(p!=60||r!=53||d!=1))continue;
        if(!L.init(a,p,r,S))continue;
        int q=18;
        for(int c:{18,36,54,72,90,108,144,180,216,270,288,360,432,540,720}){
           q=c;if(L.budget<=c*goal)break;
        }
        Grid g(L,q,lim);
        auto best=g.rank(m,count);
        int j=0;
        for(auto u:best)all.emplace_back(a,g,u,j++);
      }
    }
  }
 }
 vector<Col> cols;vector<unsigned char> used_y;int uses=0;
 int gain(const Plan&x,int u,int goal,const vector<u64>&mask,bool write){
   int q=x.q;
   auto&c=cols[u%q];if(c.count<goal)return 0;
   int b=u/q,t=b%64,h=b/64,seen=0;
   u64* v=c.words.data()+h;
   for(size_t j=0;j<mask.size();++j){
     if(!mask[j])continue;
     u64 z=v[j]>>t;if(t)z|=v[j+1]<<(64-t);
     if((z&=mask[j])==0)continue;
     seen+=__builtin_popcountll(z);
     if(!write){if(seen>=goal)return seen;continue;}
     v[j]^=z<<t;if(t)v[j+1]^=z>>(64-t);
     for(;z;z&=z-1){
       int y=int(j*64+__builtin_ctzll(z));
       if(board.orbit(x.off,u+q*y,x.s*x.p)){used_y[y]=1;++uses;}
     }
   }
   if(write)c.count-=seen;
   return seen;
 }
 void mark(const Plan&x,int floor){
    if(x.h>2500||x.t<1)return;
    int q=x.q,d=x.d;
    int goal=(floor+d-1)/d;
    if(12*x.h+1<goal)return;
    int peak=board.loc(x,cols,goal);
    if(peak<goal)return;
    ++dp;
    Legal L;test(L.init(a,x.p,x.r,x.s),"row");
    Grid g(L,x.q,x.lim);
    vector<Factor>lo,hi;
    for(int i=0;i<13;i++){
       bool low=x.mask>>i&1;
       auto&g0=g.opts[!low][i];
       test(g0.b==x.base[i],"bad baseline");
       (low?lo:hi).push_back({i,g0.ys});
    }
    set<int>xneed,yneed;
    for(int u=x.t%q;u<=min(x.lim,x.t);u+=q){xneed.insert(u);yneed.insert((x.t-u)/q);}
    auto X=polys.run(lo,xneed);
    if(X.empty())return;
    auto Y=polys.run(hi,yneed);
    if(Y.empty())return;
    vector<pair<int,int>> order;
    for(auto& [t,xs]:X)if(Y.count((x.t-t)/q))order.push_back({-int(Y.at((x.t-t)/q).size()),t});
    sort(order.begin(),order.end());
    int high=0,before=shifts;
    for(auto [n,t]:order){
       if(-n<goal)break;
       int h=(x.t-t)/q;
       auto&xs=X.at(t);auto&ys=Y.at(h);
       vector<u64> m(1+ys.back()/64);
       for(int y:ys)m[y/64]|=1ULL<<(y%64);
       vector<int> chosen; used_y.assign(ys.back()+1,0);
       for(int u:xs){
         ++queries;
         if(gain(x,u,goal,m,false)<goal)continue;
         uses=0;int z=gain(x,u,goal,m,true);if(uses==0)continue;
         test(z>=goal,"bad gain");actual+=z;
         chosen.push_back(u);++shifts;replicas+=d;
       }
       if(!chosen.empty()){
         ++slices;high=max(high,h);
         printf("%d %d %d %d %d %d %d",x.p,x.r,x.s,x.q,x.mask,t,h);
         for(int i=0;i<13;i++)printf(" %d",x.base[i]);
         printf(" %zu",chosen.size());for(int u:chosen)printf(" %d",u);
         printf(" %d",count(used_y.begin(),used_y.end(),1));for(int y:ys)if(used_y[y])printf(" %d",y);
         puts("");
       }
    }
    if(shifts>before){
       ++used;bits+=12LL*high*high;
       for(auto&v:hi)work+=12LL*high*high*v.values.size();
    }
 }
 void run(int floor,int rank=-1){
    for(auto&x:all){
       if(board.gaps==0)break;
       if(rank>=0&&x.rank>=rank)continue;
       mark(x,floor);
    }
    fprintf(stderr,"floor %d gaps %d dp %lld rows %d slices %d choices %d replicas %d live %.2fM queries %.2fM highbits %.2fM cost %.2fGB CPU %.3f\n",floor,board.gaps,dp,used,slices,shifts,replicas,actual/1e6,queries/1e6,bits/1e6,work/8e9,clock()/double(CLOCKS_PER_SEC));
    fflush(stdout);
 }
};
int main(){
 int C=225720;
 Solver z(C*360);
 z.build(4,850,340,1,12);
 sort(z.all.begin(),z.all.end());
 for(int g:{1024,256,64,16})z.run(g);
 z.all.clear();
 z.build(4,1400,620,6,12);
 z.build(4,1400,620,8,1,1);
 z.build(5,1400,620,8,1,1);
 sort(z.all.begin(),z.all.end());
 for(int g:{64,8,1})z.run(g);
 z.board.show();
 return z.board.gaps!=0;
}
