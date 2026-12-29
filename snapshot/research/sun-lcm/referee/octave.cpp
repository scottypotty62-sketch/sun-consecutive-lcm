// Independent octave checker. Read positive integer D in decimal, derive all factors here.
// Build complete sorted lists E_j of divisors in octave j by merging newly entering odd
// divisors with doubles from E_{j-1}, dropping the terms already saturated at v_2(D).
// A number in octave j is stored exactly as d*2^(126-j). Division by powers of two
// here loses nothing because we strip enough powers of three for the odd part to fit.
#include <gmpxx.h>
#include <algorithm>
#include <cassert>
#include <iostream>
#include <cstdint>
#include <vector>
#ifdef NDEBUG
#error "Use assertions"
#endif
using namespace std;
using T=unsigned __int128;
using L=uint64_t;
constexpr L BIG=L(1)<<50;
int tz(T x){
  assert(x);
  return L(x) ? __builtin_ctzll(L(x)) : 64+__builtin_ctzll(L(x>>64));
}
L score(T x,T y){
  assert(y>x);
  return static_cast<L>(min(T(BIG),x/(y-x)));
}
void row(mpz_class n){
  cout<<n;
  unsigned s=mpz_scan1(n.get_mpz_t(),0);
  n>>=s;
  assert(s<=64);
  int r=1;
  while(mpz_sizeinbase(n.get_mpz_t(),2)>125){assert(n%3==0);r*=3;n/=3;}
  cout<<" "<<r;
  size_t cnt=1;
  vector<pair<int,int>> fac;
  for(int d=3; n>1; d+=2){
    assert(d<=47);
    int e=0;
    while(n%d==0) {e++; n/=d;}
    if(e>0){fac.emplace_back(d,e);cnt*=e+1;}
  }
  vector<T> odd,prev,cur;
  odd.reserve(cnt);prev.reserve(cnt);cur.reserve(cnt);
  odd.push_back(1);
  for(auto [p,e]:fac){
    const size_t w=odd.size();
    for(size_t i=0;i<w*e;i++){
      assert(odd[i]<=(T(1)<<125)/p);
      odd.push_back(odd[i]*p);
    }
  }
  assert(odd.size()==cnt);
  sort(odd.begin(),odd.end());
  auto lo=odd.begin(); size_t visited=0;
  const T unit=T(1)<<126;
  L old=BIG;
  for(unsigned j=0;lo!=odd.end()||!prev.empty();j++) {
    auto hi=j<125?lower_bound(lo,odd.end(),T(1)<<(j+1)):odd.end();
    if(lo<hi) {assert(j<125); for(auto i=lo;i!=hi;++i)*i<<=(126-j);}
    auto i=lo;
    auto put=[&](T v) {
      while(i<hi && *i<v) cur.push_back(*i++);
      cur.push_back(v);
    };
    for(T u:prev) {
      if(j>s && tz(u)==int(127+s-j))continue;
      put(u);
    }
    cur.insert(cur.end(),i,hi);
    lo=hi;
    if(cur.empty()){assert(lo==odd.end());break;}
    assert(unit<=cur.front() && cur.back()<unit*2);
    visited+=cur.size();
    L best=BIG;
    if(j>0){
      best=score(prev.back(),cur.front()*2);
      cout<<" "<<min(old,best);
    }
    for(size_t a=1;a<cur.size();a++){
      best=min(best,score(cur[a-1],cur[a]));
    }
    old=best;
    prev.swap(cur);cur.clear();
  }
  cout<<" "<<old<<endl;
  assert(visited==cnt*(s+1));
}
int main(){mpz_class n;while(cin>>n)row(n);}
