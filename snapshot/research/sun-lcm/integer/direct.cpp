// Cross-check the terminal claim by forming the actual four summands.
// The bits in a 31-bit window encode h=-15,...,15. No parity offsets.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
using Big=unsigned __int128;
constexpr int lo=128,hi=1660,lim=hi+5,rad=15,width=2*rad+1,padding=180;
constexpr U all=(U(1)<<width)-1;
vector<int> options[lim+1];
vector<U> windows[lim+1];
U sums(int a,int b,int offset,U need){
    U got=0;
    for(int x:options[a]){
        int y=(a+b)/2-x+offset-rad;
        if (y>b||y+width<=0) continue;
        got|=windows[b].at(y+padding);
        if ((got&need)==need) break;
    }
    return got;
}
int main(){
    Big F=1;
    U L=1;
    for (int i=1;i<=22;i++) F*=i;
    for (int i=1;i<=11;i++) L=lcm(L,U(i));
    assert(F%(L/gcd(L,U(23)))==0);
    F/=L/gcd(L,U(23));
    for (int a=lo-5;a<=lim;a++){
        vector<U>& w=windows[a];
        w.resize(a+padding+2);
        for (int x=1;x<a;x++) if (F%x==0 && F%(a-x)==0) {
            options[a].push_back(x);
            for (int i=0;i<width;i++) w.at(x+padding-i)|=U(1)<<i;
        }
        sort(options[a].begin(),options[a].end(),[&](int x,int y){return abs(a-2*x)<abs(a-2*y);});
    }
    U left=0,count=0;
    for (int a=lo;a<=hi;a++) for (int b=lo;b<=hi;b++){
        U holes=all^sums(a,b,0,all);
        left+=__builtin_popcountll(holes);
        if (!holes)continue;
        for(int d=2;d<=30;d++){
            U rem=holes&(((U(1)<<(2*(d/2)+1))-1)<<(rad-d/2));
            for(int j:{1,-1,2,-2,3,-3,4,-4,5,-5}){
                if (!rem)break;
                rem&=~sums(a+j,b-j,j*d,rem);
                count++;
            }
            if (rem){cerr<<"Gap "<<a<<" "<<b<<" "<<d<<" "<<rem<<endl;return 1;}
        }
    }
    cout<<"PASS. For every a,b in [128,1660] and D=2..30, each required h has a direct solution with |j| <= 5.\n";
    cout<<left<<" initial misses, "<<count<<" windows used for adjustments.\n";
}
