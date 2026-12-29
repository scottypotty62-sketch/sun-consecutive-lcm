// Exact quotient-gap profile of all divisors, with one entry per dyadic scale.
// Input per line: key v2 p e p e ...
#include <iostream>
#include <algorithm>
#include <stdexcept>
#include <sstream>
#include <cstdint>
#include <vector>
#include <utility>
#include <string>
using namespace std;
using Large=unsigned __int128;
using Word=uint64_t;
constexpr int NB=125;
constexpr Word Cap=Word(1)<<50;
struct Mantissa { Large value; unsigned exponent; };
struct Gap{Large first=0,last=0; Word lower=Cap;};
struct Profile{
 vector<pair<int,int>> primes;
 vector<Mantissa> m;
 void enumOdd(size_t j,Large x) {
    if(j==primes.size()){
      Word wh=x>>64;
      unsigned e=wh ? 127u-__builtin_clzll(wh) : 63u-__builtin_clzll(Word(x));
      m.push_back({x<<(NB-e),e});
      return;
    }
    auto [p,a]=primes[j];
    for(int i=0;i<=a;i++){
      enumOdd(j+1,x);
      if(i<a){
        if(x>= (Large(1)<<(NB+1))/p)throw range_error("odd exponent overflow");
        x*=p;
      }
    }
 }
 Word denom(Large prev,Large next){
   if(next<prev)throw range_error("unsorted");
   if(next==prev)return Cap;
   auto q=prev/(next-prev);
   return q>Cap?Cap:Word(q);
 }
 void process(string const& str){
    istringstream in(str);
    string key; unsigned s; int p,a;
    if(!(in>>key>>s)||s>125)throw range_error("v2");
    while(in>>p){
      if(!(in>>a)||p<3||p%2==0||a<1||a>100)throw range_error("factor");
      primes.emplace_back(p,a);
    }
    enumOdd(0,1);
    unsigned high=m.back().exponent+s;
    vector<Gap> g(high+1);
    sort(m.begin(),m.end(),[](auto a,auto b){return a.value<b.value;});
    for(auto item:m){
      for(unsigned e=item.exponent;e<=item.exponent+s;e++){
        auto& gap=g[e];
        if(!gap.first)gap.first=item.value;
        if(gap.last)gap.lower=min(gap.lower,denom(gap.last,item.value));
        gap.last=item.value;
      }
    }
    for(unsigned e=0;e<=high;e++){
      if(!g[e].first)throw range_error("empty exponent band");
      if(e>0){
        auto& a=g[e-1];auto& b=g[e];
        Word wrap=denom(a.last,b.first*2);
        a.lower=min(a.lower,wrap);b.lower=min(b.lower,wrap);
      }
    }
    cout<<key;
    for(auto gap:g)cout<<" "<<gap.lower;
    cout<<endl;
 }
};
int main(){
 string line;
 while(getline(cin,line))if(!line.empty())Profile().process(line);
}
