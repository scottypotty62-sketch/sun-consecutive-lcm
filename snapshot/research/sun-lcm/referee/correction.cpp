// Referee cross-check of four-site correction. C++17, GMP. Scalar divisor lookups.
// Enumerate every total, offset, distance and adjust if necessary.
// Use the factorial deficit formula for G and integer divisibility tests.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <gmpxx.h>
#ifdef NDEBUG
#error "Enable assertions"
#endif
using namespace std;
mpz_class common(int k) {
  mpz_class mm=1, d=1, g;
  for(int i=2; i<k; ++i) mm*=i;
  for(int i=2; i<=k/2; ++i) mpz_lcm_ui(d.get_mpz_t(),d.get_mpz_t(),i);
  mpz_gcd_ui(g.get_mpz_t(),d.get_mpz_t(),k);
  d/=g;
  assert(mm%d==0);
  return mm/d;
}
void verify(int cutoff,int start,int stop,int lo,int hi,int moves) {
  const int radius=(stop-2)/2;
  const int bound=hi+moves;
  const mpz_class G=common(cutoff);
  for(int k=start; k<=stop; ++k) assert(common(k)%G==0);
  vector<vector<int>> parts(bound+1);
  vector<unsigned char> ok(bound+1,0);
  for(int x=1;x<=bound;x++) ok[x]=(G%x==0);
  for(int a=lo-moves;a<=bound;a++) {
    for(int x=1;x<a;++x) if(ok[x]&&ok[a-x]) parts[a].push_back(x);
    sort(parts[a].begin(),parts[a].end(),[a](int i,int j){return abs(a-2*i)<abs(a-2*j);});
  }
  auto exists=[&](int a,int b,int z) {
    for(int x:parts[a]) {
      const int y=z-x;
      if(y>0 && y<b && ok[y] && ok[b-y]) return true;
    }
    return false;
  };
  uint64_t tuples=0,missing=0,repaired=0;
  int largest=0;
  for(int a=lo;a<=hi;a++) for(int b=lo;b<=hi;b++) {
    for(int h=-radius;h<=radius;h++) {
      ++tuples;
      const int z=(a+b)/2+h;
      if(exists(a,b,z)) continue;
      ++missing;
      for(int D=max(2,2*abs(h));D<=stop-2;D++) {
        bool good=false;
        for(int t=1;t<=moves;t++) {
          if(exists(a+t,b-t,z+t*D)||exists(a-t,b+t,z-t*D)) {
            largest=max(largest,t); good=true; break;
          }
        }
        assert(good);
        ++repaired;
      }
    }
  }
  cout<<"k="<<start<<".."<<stop<<" G="<<G<<" a,b="<<lo<<".."<<hi
      <<" (a,b,h)="<<tuples<<" initial misses="<<missing
      <<" repaired tuples with D="<<repaired<<" largest move="<<largest<<endl;
  // Check a,b after virtual correction for every separation cutoff, pair and residual mass.
  // At fixed residual mass both extrema occur at B=0 or B=KR. Include both nearest ties.
  uint64_t c=0;
  for(int k=start;k<=stop;k++){
    int K=k-1;
    for(int p=0;p<K-2;p++)for(int q=p+2;q<K;q++)for(int cutoff=2;cutoff<=q-p;cutoff+=2){
      int D=q-p,N=(hi-lo-2)*cutoff/K;
      int b0=lo+1+((2*p+1)*N+2*D-1)/(2*D);
      int a0=lo+1+((2*(K-q)-1)*N+2*D-1)/(2*D);
      int T0=a0+b0,m0=p*T0+D*b0+T0/2;
      assert(T0<=2*hi && 0<=m0 && m0<=K*T0);
      for(int R=0;R<=N;R++)for(int B:{0,K*R}) {
        int T=T0+R;
        int Y=m0+B-p*T;
        int z=Y-T/2;
        assert(z>D);
        for(int b:{(2*z+D)/(2*D),(2*z+D-1)/(2*D)}){
          int a=T-b;
          assert(lo<=a && a<=hi && lo<=b && b<=hi && 2*abs(z-D*b)<=D);
          ++c;
        }
      }
    }
  }
  cout<<"Virtual baselines and rounding, endpoint cases="<<c<<endl;
}
int main(){
  verify(23,23,32,128,1660,6);
  verify(32,33,49,256,2658,2);
  cout<<"PASS all scalar four-site checks."<<endl;
}
