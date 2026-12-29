// A cyclic-cover test by extrema of integer buckets. No ordering or comparison
// in floating point. Standard input is supplied by the Python driver.
#include <cstdint>
#include <iostream>
#include <vector>
#include <utility>
#include <stdexcept>
#include <algorithm>
using Wide = unsigned __int128;
using UInt = std::uint64_t;

static void need(bool test, const char* error) {
  if (!test) throw std::runtime_error(error);
}
static unsigned degree(Wide x) {
  UInt high = UInt(x >> 64);
  return high ? 127U - __builtin_clzll(high) : 63U - __builtin_clzll(UInt(x));
}
struct Bucket { Wide low=0,high=0; };
struct Check {
  int line,a,b;
  UInt X,choices=0,nonempty=0;
  Wide start,stop;
  std::vector<Bucket> buckets;
  std::vector<std::pair<int,int>> factors;
  Check(int line, UInt X, int a, int b, int n) : line(line),a(a),b(b),X(X) {
    need(a>=0 && a<b && b<=96, "unsafe exponent");
    need(X>=2 && X<=0xfffff, "unsafe precision");
    need(n>0 && n<=64, "unsafe factor count");
    start=Wide(1)<<(b-1); stop=2*start;
    buckets.resize(X);
    for(int i=0;i<n;++i){
      int p,e;
      need(bool(std::cin>>p>>e), "bad factor");
      need(3<=p && p<65536 && (p&1) && 0<e && e<512,"invalid input factor");
      factors.push_back({p,e});
    }
  }
  // Every number emitted is a product of allowed powers. Completeness is
  // unnecessary for a positive result: a subset with no gap already suffices.
  void visit(int j,Wide d){
    if(j==int(factors.size())){
      if(d < (Wide(1)<<a)) return;
      ++choices;
      const Wide z=d << (b-1-degree(d)); // scaled mantissa
      need(start<=z && z<stop, "range");
      const UInt i=UInt(((z-start)*X)>>(b-1));
      need(i<X, "bucket");
      auto &r=buckets[i];
      if(!r.low || z<r.low)r.low=z;
      if(z>r.high)r.high=z;
      return;
    }
    auto [p,e]=factors[j];
    for(int u=0;u<=e && d<stop;++u,d*=p)visit(j+1,d);
  }
  void run(){
    visit(0,1);
    Wide first=0,prev=0;
    for(auto [L,H]:buckets)if(L){
      ++nonempty;
      if(!first)first=L;
      if(prev)need((X+1)*prev>=X*L,"interbucket gap");
      need((X+1)*L>=X*H,"intrabucket gap");
      prev=H;
    }
    need(first!=0 && (X+1)*prev>=X*2*first,"wrap gap");
    std::cout<<line<<' '<<X<<' '<<choices<<' '<<nonempty<<'\n';
  }
};
int main(){
  int line,a,b,n; UInt X;
  while(std::cin>>line>>X>>a>>b>>n) {
    try { Check(line,X,a,b,n).run(); }
    catch(const std::exception& e) {
      std::cerr<<"cyclic certificate index "<<line<<": "<<e.what()<<'\n';
      return 1;
    }
  }
  if(!std::cin.eof()) return 2;
}
