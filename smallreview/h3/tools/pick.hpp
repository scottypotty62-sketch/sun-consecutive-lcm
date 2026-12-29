#include <unordered_set>
struct Slice {
 int s,r,q,m,base,w,t,h,cost=0;
 vector<int>X,Y,select;
 vector<u64> up,rev;
 int lo,hi;
 static vector<u64> pack(const vector<int>& Y,int lo,int hi,int mirror){
   vector<u64> ans(1+(hi-lo)/64);
   for(int v:Y){
     int j=(mirror?mirror-v:v)-lo;
     ans[j/64]|=1ULL<<(j%64);
   }
   return ans;
 }
};
vector<Slice> slices;
void capture(int s,int r,int q,int mask,int base,int w,int t,int h,const vector<int>&X,const vector<int>&Y){
 if(X.empty()||Y.empty())return;
 Slice a;
 a.s=s;a.r=r;a.q=q;a.m=mask;a.base=base;a.w=w;a.t=t;a.h=h;a.X=X;a.Y=Y;
 a.lo=Y.front();a.hi=Y.back();
 a.up=Slice::pack(Y,a.lo,a.hi,0);
 a.rev=Slice::pack(Y,11*h-a.hi,11*h-a.lo,11*h);
 slices.push_back(std::move(a));
}
struct Picker {
 int P,C,q,A,T,M,inv;
 vector<vector<u64>> cols;
 long long marks=0,used=0;
 Picker(int p,int c,int q):P(p),C(c),q(q),A(q/7),T(p*c),M(T/A){
   test(q%7==0&&T%7&&T%A==0,"bad common scale");
   for(long long i=1;;i+=T)if(i%7==0){inv=i/7;break;}
   cols.resize(A,vector<u64>(M/64+5));
 }
 inline u64 read(const u64* col,int b)const{
   int w=b/64,i=b%64;
   u64 x=col[w]>>i;
   if(i)x|=col[w+1]<<(64-i);
   if(b+64>M)x|=col[0]<<(M-b);
   return x;
 }
 inline void put(u64* col,int b,u64 x){
   int w=b/64,i=b%64;
   col[w]|=x<<i;
   if(i)col[w+1]|=x>>(64-i);
   if(b+64>M)col[0]|=x>>(M-b);
 }
 int probe(int v,const vector<u64>& Y,int goal,bool write){
   int b=v/A;
   auto col=cols[v%A].data();
   int gain=0;
   for(u64 y:Y) {
     if(b>=M)b-=M;
     if(y){
       u64 add=y&~read(col,b);
       gain+=__builtin_popcountll(add);
       if(write)put(col,b,add);else if(gain>=goal)return gain;
     }
     b+=64;
   }
   return gain;
 }
 int benefit(const Slice& z,int x,int goal,bool write) {
    int d=P*z.s;
    int start=(1LL*(z.r*z.s+z.w+x)*inv)%d;
    int gain=0;
    for(int a=start;a<T;a+=d){
      int v=a+A*z.lo;if(v>=T)v-=T;
      gain+=probe(v,z.up,goal-gain,write);
      if(write){
         int e=T-a-A*z.hi;
         if(e<0)e+=T;if(e==T)e=0;
         gain+=probe(e,z.rev,goal-gain,true);
      }else if(gain>=goal)return gain;
    }
    return gain;
 }
 int count()const{
   int total=0;
   for(auto& col:cols){
     for(int i=0;i<M/64;i++)total+=__builtin_popcountll(col[i]);
     if(M%64)total+=__builtin_popcountll(col[M/64]&((1ULL<<(M%64))-1));
   }
   test(total==marks,"gain count");
   return total;
 }
 void run(){
   long long options=0;
   for(auto&z:slices)options+=z.X.size();
   std::cerr<<"slices "<<slices.size()<<" options "<<options<<" CPU "<<double(clock())/CLOCKS_PER_SEC<<"\n";
   std::sort(slices.begin(),slices.end(),[&](const Slice&x,const Slice&y){
       double a=double(x.Y.size())/(1+x.h*x.h/80000.0)/x.s;
       double b=double(y.Y.size())/(1+y.h*y.h/80000.0)/y.s;
       if(a!=b)return a>b;
       return std::tie(x.s,x.r,x.q,x.m,x.t)<std::tie(y.s,y.r,y.q,y.m,y.t);
   });
   for(int floor:{4096,1024,256,64,16,4,1}){
      for(auto&z:slices) {
        int max=z.Y.size()*(C/z.s);
        if(max<floor)continue;
        for(int x:z.X){
          int g=benefit(z,x,floor,false);
          if(g<floor)continue;
          marks+=benefit(z,x,floor,true);
          z.select.push_back(x);++used;
        }
      }
      std::cerr<<"floor "<<floor<<" uncovered "<<T-count()<<" shifts "<<used<<" CPU "<<double(clock())/CLOCKS_PER_SEC<<"\n";
      if(marks==T)break;
   }
   int count=0,slots=0;
   std::map<std::pair<int,int>,int> seen;
   for(auto&z:slices)if(!z.select.empty()){
      ++count;slots+=z.Y.size();
      auto id=std::make_pair(z.r,z.m);
      seen[id]=std::max(seen[id],z.h);
      std::cout<<z.s<<' '<<z.r<<' '<<z.q<<' '<<z.m<<' '<<z.base<<' '<<z.w<<' '<<z.t<<' '<<z.h<<' '<<z.select.size();
      for(int x:z.select)std::cout<<' '<<x;
      std::cout<<' '<<z.Y.size();for(int y:z.Y)std::cout<<' '<<y;
      std::cout<<'\n';
   }
   long long work=0;int maxH=0;
   for(auto[_,h]:seen){maxH=std::max(maxH,h);work+=h*h*11;}
   std::cerr<<"grids "<<seen.size()<<" high rows "<<count<<" shifts "<<used<<" upper_bits "<<slots<<" maxH "<<maxH<<" gridbits "<<work<<"\n";
   std::cerr<<(marks==T?"PASS":"INCOMPLETE")<<" T "<<T<<" A "<<A<<" M "<<M<<"\n";
 }
};
