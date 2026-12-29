#pragma once
// Finite products of bivariate polynomials over the Boolean semiring.
// Each factor belongs to a single site. A monomial at exponents (s,z)
// records a normalized increment s and contribution z=i*s to its moment.
#include <algorithm>
#include <vector>
#include <string>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <sstream>
#include <iostream>
#include <stdexcept>
#include <set>
#include <map>
#include <numeric>
#include <memory>
#include <fstream>
#include <cstring>
#include <ctime>
#include <tuple>
namespace audit {
using std::vector;
using std::pair;
using std::uint64_t;
using u64=uint64_t;
using u128=unsigned __int128;
using std::string;
void test(bool v, const char* msg) { if (!v) throw std::runtime_error(msg); }
inline u64 to64(u128 v) { test(v<=UINT64_MAX,"u64 overflow"); return u64(v); }
inline int small(u128 v) { test(v<=(unsigned)INT32_MAX,"index overflow"); return int(v); }
struct Factor {
    int site;
    vector<int> values;
};
struct Used { int lo=0,hi=0; };
struct Matrix {
    int pitch=0;
    size_t cap=0;
    std::unique_ptr<u64[]> storage;
    vector<Used> bound;
    void reset(int rows, int width) {
        pitch=width;
        size_t need=size_t(rows)*width;
        test(need<=30000000,"matrix resource guard");
        if(need>cap) {
            cap=need+need/8;
            storage.reset(new u64[cap]);
        }
        bound.assign(rows,{});
    }
    u64* row(int s) {return storage.get()+size_t(s)*pitch;}
    void combine(int s, Matrix& from, int f, int offset) {
        const Used src=from.bound[f];
        if(src.hi==0) return;
        const int a=src.lo+(offset>>6),m=src.hi-src.lo,cut=offset&63;
        const int b=a+m+(cut!=0);
        assert(a>=0 && b<=pitch);
        Used& dest=bound[s];
        u64* __restrict__ out=row(s);
        const u64* __restrict__ in=from.row(f)+src.lo;
        if(dest.hi==0){
            std::fill(out+a,out+b,u64(0));
            dest={a,b};
        } else {
            if(a<dest.lo) {std::fill(out+a,out+dest.lo,u64(0));dest.lo=a;}
            if(b>dest.hi) {std::fill(out+dest.hi,out+b,u64(0));dest.hi=b;}
        }
        out+=a;
        if(cut==0) {
            for(int j=0;j<m;++j) out[j]|=in[j];
        } else {
            out[0]|=in[0]<<cut;
            for(int j=1;j<m;++j) out[j]|=(in[j]<<cut)|(in[j-1]>>(64-cut));
            out[m]|=in[m-1]>>(64-cut);
        }
    }
};
vector<int> decode(const u64 *x,int lo,int hi,int origin=0) {
    vector<int> ans;
    for(int j=lo;j<hi;++j){
        u64 mask=x[j];
        while(mask){
            ans.push_back(origin+64*j+__builtin_ctzll(mask));
            mask&=mask-1;
        }
    }
    return ans;
}
struct Engine {
    Matrix A,B;
    // Evaluate a polynomial product at one x degree. Multiplication order
    // does not change the support. Signed moments are not used.
    vector<int> run(vector<Factor> factors,int t, int order=0) {
        test(t>=0&&t<=30000,"target outside resource guard");
        int left=1000,right=-1;
        for(auto& f:factors) {
            test(f.site>=0&&f.site<22&&!f.values.empty()&&f.values.front()==0&&std::is_sorted(f.values.begin(),f.values.end()),"bad factor");
            if(f.values.size()>1) {left=std::min(left,f.site);right=std::max(right,f.site);}
        }
        if(t==0)return {0};
        factors.erase(std::remove_if(factors.begin(),factors.end(),[](auto& f){return f.values.size()==1;}),factors.end());
        const int n=factors.size();
        if(n==0)return {};
        test(n<=22,"too many factors");
        if(order<4) {
            std::stable_sort(factors.begin(),factors.end(),[](auto& x,auto& y){return x.values.size()<y.values.size();});
            if(order==0||order==1) {
                vector<Factor> f(n);
                int a=0,b=n-1; bool place=(order==0);
                while(!factors.empty()){
                    f[place?a++:b--]=std::move(factors.back());factors.pop_back();place=!place;
                }
                factors=std::move(f);
            }
            if(order==3)std::reverse(factors.begin(),factors.end());
        }
        // Suffix projected onto the x exponent. s is feasible at a
        // boundary exactly when the remaining sites can contribute t-s.
        vector<vector<unsigned char>> allow(n+1,vector<unsigned char>(t+1,0));
        vector<vector<int>> keep(n+1);
        allow[n][t]=1; keep[n].push_back(t);
        for(int j=n-1;j>0;--j) {
            for(int s:keep[j+1]){
                for(int a:factors[j].values) {
                    if(a>s)break;
                    allow[j][s-a]=1;
                }
            }
            for(int s=0;s<=t;s++)if(allow[j][s])keep[j].push_back(s);
        }
        int pitch=1+n+(right-left)*t/64;
        A.reset(t+1,pitch);B.reset(t+1,pitch);
        A.row(0)[0]=1;A.bound[0]={0,1};
        Matrix *curr=&A,*next=&B;
        vector<int> active{0};
        for(int j=0;j<n;++j){
            const auto& opt=factors[j].values;
            const int weight=factors[j].site-left;
            if(j)std::fill(next->bound.begin(),next->bound.end(),Used{});
            if(active.size()<=keep[j+1].size()) {
                for(int s:active)for(int a:opt) {
                    if(a>t-s)break;
                    if(allow[j+1][s+a])next->combine(s+a,*curr,s,a*weight);
                }
            } else {
                for(int s:keep[j+1])for(int a:opt) {
                    if(a>s)break;
                    next->combine(s,*curr,s-a,a*weight);
                }
            }
            std::swap(curr,next);
            active.clear();
            for(int s:keep[j+1])if(curr->bound[s].hi>0)active.push_back(s);
            if(active.empty())return {};
        }
        Used b=curr->bound[t];
        auto ans=decode(curr->row(t),b.lo,b.hi,left*t);
        test(ans.empty()||ans.back()<=right*t,"moment support escaped geometric range");
        return ans;
    }
};
// For each residue, list the quotients present among the low moments.
// Remove duplicate constraints before forming the intersection. For each
// quotient the high-moment set translates as a whole.
vector<int> complete(const vector<int>& x,const vector<int>& y,int b) {
    test(b>0,"nonpositive base");
    if(x.size()<size_t(b)||y.empty())return {};
    vector<vector<int>> lists(b);
    for(int v:x)lists[v%b].push_back(v/b);
    std::sort(lists.begin(),lists.end(),[](auto& x,auto& y){
        return x.size()==y.size()?x<y:x.size()<y.size();
    });
    if(lists[0].empty())return {};
    lists.erase(std::unique(lists.begin(),lists.end()),lists.end());
    vector<u64> upper(1+y.back()/64);
    for(int v:y)upper[v/64]|=u64(1)<<(v%64);
    const int w=2+(x.back()/b+y.back())/64;
    vector<u64> ans(w,UINT64_MAX),one(w);
    for(auto& li:lists){
        std::fill(one.begin(),one.end(),u64(0));
        for(int v:li) {
            const int r=v%64,q=v/64;
            for(size_t t=0;t<upper.size();++t) {
                one[t+q]|=upper[t]<<r;
                if(r)one[t+q+1]|=upper[t]>>(64-r);
            }
        }
        u64 nonempty=0;
        for(int t=0;t<w;t++) nonempty|=ans[t]&=one[t];
        if(!nonempty)return {};
    }
    return decode(ans.data(),0,w);
}
} // namespace audit
