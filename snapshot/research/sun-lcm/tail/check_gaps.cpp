#include <algorithm>
#include <cstdint>
#include <vector>
#include <iostream>
#include <sstream>
#include <cassert>
#include <gmpxx.h>
#ifdef NDEBUG
#error "This verifier requires assertions"
#endif
static_assert(sizeof(unsigned long)>=8, "64-bit unsigned long required");
using namespace std;
using u128=unsigned __int128;
struct Entry{ uint64_t hi; int exp; };
void list(vector<Entry>& out,const vector<pair<int,int>>& pr,unsigned i,mpz_class n){
 if(i==pr.size()){
  int e=mpz_sizeinbase(n.get_mpz_t(),2)-1;
  out.push_back({mpz_class((n<<61)>>e).get_ui(),e});
  return;
 }
 auto [p,a]=pr[i];
 for(int j=0;j<=a;j++){list(out,pr,i+1,n);n*=p;}
}
struct interval{uint32_t mn=UINT32_MAX,mx=0;};
int main(){
 string line;
 while(getline(cin,line)){
  int k,e,lo,hi,p,a;
  istringstream in(line);
  if(!(in>>k>>e>>lo>>hi))continue;
  assert(e>1&&e<=25&&lo>=0&&hi>lo&&hi<400);
  vector<pair<int,int>> pr[2];
  size_t c[2]={1,1};
  while(in>>p>>a){
   assert(p>=3&&p<1000&&a>=1&&a<100);
   int j=(c[0]>c[1]);
   pr[j].push_back({p,a});c[j]*=a+1;
  }
  vector<Entry> A,B;
  list(A,pr[0],0,mpz_class(1));list(B,pr[1],0,mpz_class(1));
  sort(B.begin(),B.end(),[](Entry x,Entry y){return x.exp<y.exp;});
  size_t n=size_t(1)<<e;
  vector<interval> hit(n);
  for(auto x:A){
   auto first=lower_bound(B.begin(),B.end(),lo-1-x.exp,[](Entry y,int m){return y.exp<m;});
   auto last=lower_bound(first,B.end(),hi-x.exp,[](Entry y,int m){return y.exp<m;});
   for(auto it=first;it!=last;it++){
    u128 z=u128(x.hi)*it->hi;
    int w=int(z>>123);
    int b=x.exp+it->exp+w;
    if(b<lo||b>=hi)continue;
    int s=122+w-31;
    uint64_t bin=z>>s;
    if(((z+(u128(1)<<63))>>s)!=bin)continue;
    size_t j=(bin>>(31-e))-n;
    assert(j<n);
    interval& v=hit[j];v.mn=min(v.mn,uint32_t(bin));v.mx=max(v.mx,uint32_t(bin));
   }
  }
  uint64_t denom=1ull<<30,prev=0,first=0;
  auto add=[&](uint64_t nl,uint64_t nu){denom=min(denom,nl/(nu-nl));};
  for(auto v:hit)if(v.mx){
   if(prev)add(prev,uint64_t(v.mn)+1);
   else first=v.mn;
   add(v.mn,uint64_t(v.mx)+1);
   prev=v.mx;
  }
  assert(prev>0);
  add(prev,2*(first+1));
  cout<<denom<<" "<<line<<endl;
 }
}
