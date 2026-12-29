/*
 * A direct merge of *all* divisors, with no binary normalization,
 * odd-divisor grouping, initial factor removal or floating point.
 * Read positive decimal integers (smooth over p <= 47) from stdin.
 * Print each profile on one line: F, tau(F), X_0,...,X_t.
 */
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <queue>
#include <vector>
#include <gmpxx.h>
using num=mpz_class;
unsigned msb(const num& d){ return mpz_sizeinbase(d.get_mpz_t(),2)-1; }
using u64 = std::uint64_t;
using std::vector;

struct Cursor {
    num d;
    std::size_t i, j;
    bool operator<(const Cursor &b) const { return d>b.d; }
};

void profile(const num F) {
    // In our application F < 2^192. The only large comparison product
    // below is bounded by 2^192 * 2^50, so 256 bits are sufficient.
    assert(F>1 && F<(num(1)<<192));
    num rest=F;
    vector<num> left={1}, right={1};
    u64 tau=1;
    for(unsigned p=2;p<50;++p){
        unsigned e=0;
        while(rest%p==0){rest/=p;++e;}
        if(!e)continue;
        auto& T=left.size()*(e+1)<=2000000 ? left : right;
        std::size_t n=T.size();
        tau*=e+1;
        for(unsigned a=1;a<=e;++a) for(std::size_t j=0;j<n;++j)
            T.push_back(T[(a-1)*n+j]*p);
    }
    assert(rest==1 && left.size()*right.size()==tau);
    std::sort(left.begin(),left.end());
    // Every divisor is a product left[i] * right[j] for a unique i,j.
    std::priority_queue<Cursor> heap;
    for(std::size_t j=0;j<right.size();++j)heap.push({right[j],0,j});
    // For each gap [u,v], charge the exact floor(u/(v-u)) (capped)
    // to both dyadic bins. Prove there are no skipped bins.
    vector<u64> bounds(msb(F)+1, u64(1)<<50);
    num prev=0;
    unsigned last=0;
    u64 scanned=0;
    while(!heap.empty()){
        Cursor c=heap.top();
        heap.pop();
        const auto bin=msb(c.d);
        if(scanned==0){ assert(c.d==1); }
        else {
            assert(prev<c.d && last<=bin && bin<=last+1);
            num gap=c.d-prev;
            assert(gap<=prev);
            if(gap*std::max(bounds[last],bounds[bin])>prev){
                u64 ratio=num(prev/gap).get_ui();
                bounds[last]=std::min(bounds[last],ratio);
                bounds[bin]=std::min(bounds[bin],ratio);
            }
        }
        ++scanned;
        last=bin;prev=c.d;
        if(++c.i<left.size()){
            c.d=left[c.i]*right[c.j];
            heap.push(c);
        }
    }
    assert(scanned==tau && prev==F);
    std::cout<<F<<" "<<tau;
    for(u64 y:bounds)std::cout<<" "<<y;
    std::cout<<"\n"<<std::flush;
}
int main(){
    num F;
    while(std::cin>>F) profile(F);
    return std::cin.eof()?0:1;
}
