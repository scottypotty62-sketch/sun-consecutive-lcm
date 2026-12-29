#include <algorithm>
#include <iostream>
#include <cstdint>
#include <vector>
#include <stdexcept>
#include <string>
#include <cmath>
using namespace std;
using Word=uint64_t;
struct Quad {
 int k,lo,hi,dmin,dmax,slack,pad,lim,width;
 vector<int> walk;
 vector<Word> rows;
 bool divides(int m){
    if(m<1)return false;
    int v=m;
    for(int p=2;p<=min(k-1,m)&&v>1;p++){
        if(v%p)continue;
        int e=0;
        while(v%p==0){v/=p;e++;}
        int q=p;
        while(q<k){
            e-=(k/q-1)+(2*q>k);
            q*=p;
        }
        if(e>0)return false;
    }
    return v==1;
 }
 Word const* row(int t)const{
    return rows.data()+t*width+pad;
 }
 bool hit(int a,int b,int h)const{
    int e=h-(!(a&1)&&(b&1));
    int off=(64*pad-e)/64-pad;
    int rot=(-e+64*pad)%64;
    Word const* x=row(a);
    Word const* y=row(b)+off;
    for(int j:walk){
        if(!x[j])continue;
        Word w=y[j]>>rot;
        if(rot)w|=y[j+1]<<(64-rot);
        if(x[j]&w)return true;
    }
    return false;
 }
 int go(){
    if(!(k>=15&&k<80&&dmin>=2&&dmax<=80&&dmax>=dmin&&lo>slack&&hi>=lo&&hi<=30000&&slack>=0&&slack<16))throw logic_error("bad input");
    lim=hi+slack;
    int n=(lim+127)/128;
    pad=(dmax*(slack+1))/64+2;
    width=2*(n+pad);
    rows.assign((lim+1)*width,0);
    vector<int> ok(lim+1);
    for(int m=1;m<=lim;m++)ok[m]=divides(m);
    for(int t=lo-slack;t<=lim;t++)
     for(int i=1;i<t;i++)if(ok[i]&&ok[t-i]){
        int pos=i-t/2+n*64;
        rows[t*width+pad+pos/64]|=Word(1)<<(pos%64);
     }
    for(int i=0;i<n;i++){walk.push_back(n+i);walk.push_back(n-1-i);}
    Word misses=0; int worst=0;
    for(int a=lo;a<=hi;a++)for(int b=lo;b<=hi;b++){
        for(int h=-dmax/2;h<=dmax/2;h++){
            if(hit(a,b,h))continue;
            misses++;
            for(int d=max(dmin,2*abs(h));d<=dmax;d++){
                int u;
                for(u=1;u<=slack;u++)if(hit(a+u,b-u,h+u*d)||hit(a-u,b+u,h-u*d))break;
                if(u>slack){
                    cout<<"FAIL "<<a<<" "<<b<<" "<<d<<" "<<h<<endl;
                    return 1;
                }
                worst=max(worst,u);
            }
        }
    }
    cout<<"PASS "<<misses<<" "<<worst<<endl;
    return 0;
 }
};
int main(){
 int k,a,b,x,y,s;
 while(cin>>k>>a>>b>>x>>y>>s){
    cout<<k<<" "<<a<<" "<<b<<" "<<x<<" "<<y<<" "<<s<<" ";
    Quad q;q.k=k;q.lo=a;q.hi=b;q.dmin=x;q.dmax=y;q.slack=s;
    q.go();
 }
}
