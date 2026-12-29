// Verify an externally supplied, run-length-encoded descent one pair at a time.
// This code does not choose the actions or try to match an optimization policy.
// The Python driver checks each mantissa list using a separate C++ program.
#include <gmpxx.h>
#include <sstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <array>
#include <algorithm>
#include <utility>
#include <vector>
using Z = mpz_class;
using L = unsigned long;
static_assert(sizeof(L)>=8);
using std::string;
static int k=0,d=0,j=0;
void test(bool ok,const string& item) {
  if(!ok)throw std::runtime_error("k="+std::to_string(k)+", d="+std::to_string(d)
   +", j="+std::to_string(j)+": "+item);
}
Z fac(int x) {Z a; mpz_fac_ui(a.get_mpz_t(),x);return a;}
Z choose(int n,int r){Z a;mpz_bin_uiui(a.get_mpz_t(),n,r);return a;}
Z pwr(L a,L n){Z x;mpz_ui_pow_ui(x.get_mpz_t(),a,n);return x;}
Z mul_2exp(const Z& a,L n){return a<<n;}
Z cdiv(const Z& a,const Z& b){Z q;mpz_cdiv_q(q.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return q;}
bool divides(const Z& a,const Z& b){return a>0 && mpz_divisible_p(b.get_mpz_t(),a.get_mpz_t());}
Z rootup(const Z& n,L r){
  Z x;int yes=mpz_root(x.get_mpz_t(),n.get_mpz_t(),r); if(!yes)++x;return x;
}
int log2floor(L n){test(n!=0,"log input");return int(8*sizeof(L))-1-__builtin_clzl(n);}
std::vector<int> primes() {
  std::vector<int> p;bool divisible[4096]={};
  for(int q=2;q<4096;q++)if(!divisible[q]){
    p.push_back(q);
    for(int j=q+q;j<4096;j+=q)divisible[j]=true;
  }return p;
}
struct Net {L X=0;Z U=1,V=1,Q=1;};
std::array<Net,106> nets;
void load(){
  for(int i=1;i<=105;i++){
    int id,type,n;
    test(bool(std::cin>>id>>type>>n)&&id==i&&n>0,"header");
    auto& row=nets[i];
    if(type==1) {
      int a,b;
      test(bool(std::cin>>row.X>>a>>b)&&0<=a&&a<b&&b<=96,"cycle");
      Z F=1;
      for(int f=0;f<n;f++) {
        int p,e;
        test(bool(std::cin>>p>>e) && p>0&&(p&1)&&e>0,"odd");
        F*=pwr(p,e);
      }
      row.U=cdiv(F,pwr(2,a));
      row.V=pwr(2,b);
      row.Q=mul_2exp(F,b-a);
    } else {
      int h;
      test(type==2&&bool(std::cin>>h)&&h>=1&&h<=45,"pair list");
      row.X=1UL<<h;
      for(int f=0;f<n;f++) {
        Z a,b;
        test(bool(std::cin>>a>>b)&&a>=b&&b>0,"pair");
        test(a*row.V*row.X<=b*row.U*(row.X+1),"ratio");
        row.U*=a;row.V*=b;
      }
      test(row.U*(row.X+1)>=2*row.V*row.X,"ratio terminal");
      row.Q=row.U*row.V;
    }
    test(row.X>1&&row.U>0&&row.V>0&&row.Q>0,"positive");
  }
}
int main(){
  load();
  auto primes1=primes();
  int paths=0,steps=0,span=0,needed=0,inds=0;
  int maxk=0,maxd=0;
  Z Lam=1;
  for(int h=1;h<=31;h++)mpz_lcm_ui(Lam.get_mpz_t(),Lam.get_mpz_t(),h);
  for(k=50;k<=4095;k++) {
    int K=k-1,H=k/2,Lend=39*k/100,s=std::max(3,k/18),g=k==53?3:2,pi=0;
    Z M=fac(K),W=1,G=1,E=1;
    for(int p:primes1) {
      if(p>=k)break;
      ++pi;
      int eg=0,ee=0;
      for(int q=p;q<k;q*=p) {
        W*=p;eg+=std::max(1,k/q-1);
        int u=k%q;
        if(u>0&&u<Lend)ee+=(Lend-1-u)/q;
      }
      G*=pwr(p,eg); E*=pwr(p,ee);
    }
    test(divides(G,M)&&divides(W,G)&&divides(fac(K/2),G),"common divisor");
    int pair_budget=(k-pi-2*s-8-(g-1))/2;
    test(pi+s<=Lend && pi+2*s+4<=H && pair_budget>=1,"site availability");
    test(2*pair_budget+g-1<=k-pi-2*s-8,"nested count");
    Z T=1;
    for(int h=0;h<4;h++) {
      test(divides(T*W,G),"flexible radix");
      Z V=G/(T*W);
      int b=k-1;
      if(h<3) {
        b=H;
        while(b>1 && !mpz_divisible_ui_p(V.get_mpz_t(),b))--b;
      }
      test(b>=2 && b<k && (h==3||2*b-1<k),"radix");
      T*=b;
    }
    int t=log2floor(K)+1, B=1<<(log2floor(k)+1), h=H-1-B/32;
    test(B>k&&h>=1&&h<=K-h,"shift");
    Z C=std::max<Z>(M/choose(K,h),M>>mpz_scan1(M.get_mpz_t(),0));
    Z S0=Lam*cdiv(32*31*(k+3*T+C+pi*sqrt(M)),Lam);
    test(S0<=M&&divides(Lam,S0),"slope");
    Z nested=M/choose(K,H), cost=M/choose(K,Lend-1);
    std::vector<Z> limits;
    for(int j=0;j<s;j++) {
      int e=Lend-pi-j;
      test(e>0,"rank");
      Z den=std::max<Z>(k,rootup(E,e));
      limits.push_back(std::max<Z>(cost,M/den));
    }
    bool checked[106]={};
    Z tstop=(T-2)/(2*k);
    for(d=1;d<=16;d*=2) {
      int kk,dd;
      Z end;
      test(bool(std::cin>>kk>>dd>>end)&&kk==k&&dd==d,"path index");
      string line;
      std::getline(std::cin,line);
      std::stringstream p(line);
      Z A=S0/d;
      test(A*d==S0,"integral cap");
      j=0;
      while(p>>std::ws && p.peek()!=std::char_traits<char>::eof()) {
        int id,m;char sep;
        test(bool(p>>id>>sep>>m)&&sep==':'&&id>=-105&&id<=105&&id!=0&&1<=m&&m<=4095,"run");
        int z=std::abs(id);
        auto& net=nets[z];
        if(!checked[z]){
          test(divides(mul_2exp(net.Q,t),G),"net not legal");
          checked[z]=true;
          ++inds;
        }
        const L X=net.X;
        const Z& U=id>0?net.U:net.V;
        const Z V=id>0?net.V:2*net.U;
        for(int h1=0;h1<m;h1++,j++) {
          test(A>tstop&&j<s+pair_budget,"exhausted");
          int f=2;
          if(j<s) {
            f=j==s-1?(4*k+g-1)/g:16;
            test(A>=32*V && X>=60UL*(f-1),"exterior");
            test(A*U<=limits[j],"exterior cap");
            if(A*U>cost)++needed;
          } else {
            test(A>=16*V && X*(g+2*(j-s))>=16UL*k,"nested");
            test(A*U<=nested,"nested cap");
          }
          test((f-1)*A>=2*X,"reserve");
          A=(f*A)/X;
        }
      }
      test(A>=1 && A<=tstop && A==end,"wrong stopping cap");
      if(j>span){span=j;maxk=k;maxd=d;}
      steps+=j;
      ++paths;
    }
    if((k%512)==0||k==50||k==4095)
      std::cout<<"through "<<k<<", paths "<<paths<<", steps "<<steps<<std::endl;
  }
  std::cin>>std::ws;
  test(std::cin.eof()&&paths==4046*5,"length");
  std::cout<<"Verified "<<paths<<" paths and "<<steps<<" transitions. Longest "<<span
     <<" at k="<<maxk<<" and d="<<maxd<<".\nRank improvement used "<<needed
     <<" times. Checked "<<inds<<" net divisibilities.\n";
}
