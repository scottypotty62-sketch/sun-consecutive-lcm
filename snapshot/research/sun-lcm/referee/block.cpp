// Large-number arithmetic for the direct witness diagnostic. Read k, n, r in hex after k.
// Stream D_i = gcd((k-1)!,product_{h!=i}(r+h)) via modular prefix and suffix products.
// Then read the proposed multipliers and check sum and lcm by exact balanced product trees.
#include <cassert>
#include <iostream>
#include <vector>
#include <string>
#include <gmpxx.h>
#ifdef NDEBUG
#error "Enable assertions"
#endif
using namespace std;
using Z=mpz_class;
Z combine(const vector<Z>& v,int a,int b,bool least){
    if(b-a==1)return v[a];
    int m=(a+b)/2;
    Z x=combine(v,a,m,least),y=combine(v,m,b,least);
    if(least)return lcm(x,y);
    return x*y;
}
int main(){
    int k;
    string ns,rs;
    cin>>k>>ns>>rs;
    assert(k>=3&&k<=8192);
    Z n(ns,16),r(rs,16),M;
    assert(n>0&&r>0);
    mpz_fac_ui(M.get_mpz_t(),k-1);
    vector<Z> x(k),post(k+1),terms(k);
    post[k]=1;
    for(int i=k-1;i>=0;i--){x[i]=r+i;post[i]=post[i+1]*x[i]%M;}
    Z pre=1;
    for(int i=0;i<k;i++){
        Z D=gcd(pre*post[i+1],M);
        cout<<D.get_str(16)<<"\n";
        pre=pre*x[i]%M;
    }
    cout<<flush;
    Z sum=0;
    for(int i=0;i<k;i++){
        string text;
        if(!(cin>>text))return 2;
        Z c(text,16);
        assert(c>=1);
        terms[i]=c*x[i];sum+=terms[i];
    }
    assert(sum==n);
    Z W=combine(x,0,k,false);
    assert(combine(terms,0,k,true)==W);
    cout<<"PASS "<<mpz_sizeinbase(W.get_mpz_t(),2)<<endl;
}
