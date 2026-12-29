#include "poly.hpp"
using namespace audit;

// Degree-restricted support products with several requested totals in one sweep.
// A separate engine keeps absolute site positions in the exponents, allowing
// the product to be accumulated directly in weight order.
struct Families {
    Matrix A,B;
    // A factor need not include zero here. All allowed coefficients are nonnegative.
    std::map<int,vector<int>> run(vector<Factor> factors,std::set<int> needed){
        std::map<int,vector<int>> out;
        if(needed.empty())return out;
        int t=*needed.rbegin();
        test(*needed.begin()>=0&&t<12000,"unsupported target range");
        factors.erase(std::remove_if(factors.begin(),factors.end(),[](auto&f){return f.values.size()==1&&f.values.front()==0;}),factors.end());
        int n=factors.size(),right=0;
        for(auto& f:factors)right=std::max(f.site,right);
        if(n==0){if(needed.count(0))out[0]={0};return out;}
        std::stable_sort(factors.begin(),factors.end(),[](auto& a,auto& b){return a.values.size()<b.values.size();});
        vector<Factor> seq(n);
        int a=0,b=n-1;
        for(int i=0;i<n;i++){seq[i%2==0?b--:a++]=std::move(factors.back());factors.pop_back();}
        vector<vector<char>> ok(n+1,vector<char>(t+1));
        vector<vector<int>> sup(n+1);
        sup[n]={needed.begin(),needed.end()};
        for(int v:needed)ok[n][v]=1;
        for(int j=n-1;j>0;--j){
            for(int v:sup[j+1]){
                for(int x:seq[j].values){
                    if(x>v)break;
                    ok[j][v-x]=1;
                }
            }
            for(int v=0;v<=t;++v)if(ok[j][v])sup[j].push_back(v);
        }
        int pitch=1+n+right*t/64;
        A.reset(t+1,pitch);B.reset(t+1,pitch);
        A.row(0)[0]=1;A.bound[0]={0,1};
        Matrix *curr=&A,*next=&B;
        vector<int> active{0};
        for(int j=0;j<n;++j){
            const int weight=seq[j].site;
            const auto& opt=seq[j].values;
            std::fill(next->bound.begin(),next->bound.end(),Used{});
            if(active.size()<=sup[j+1].size()) {
                for(int s:active)for(int x:opt){
                    if(x>t-s)break;
                    if(ok[j+1][s+x])next->combine(s+x,*curr,s,x*weight);
                }
            } else {
                for(int s:sup[j+1])for(int x:opt){
                    if(x>s)break;
                    next->combine(s,*curr,s-x,x*weight);
                }
            }
            std::swap(curr,next);active.clear();
            for(int s:sup[j+1])if(curr->bound[s].hi>0)active.push_back(s);
            if(active.empty())return out;
        }
        for(int x:active){
            Used b=curr->bound[x];
            out[x]=decode(curr->row(x),b.lo,b.hi);
            test(out[x].back()<=right*x,"support outside range");
        }
        return out;
    }
};
void shifted(u64* dst,const vector<u64>& src,int shift){
    int d=shift>>6,r=shift&63;
    dst+=d;
    int n=src.size();
    if(!r)for(int i=0;i<n;++i)dst[i]|=src[i];
    else {
        dst[0]|=src[0]<<r;
        for(int i=1;i<n;++i)dst[i]|=(src[i]<<r)|(src[i-1]>>(64-r));
        dst[n]|=src[n-1]>>(64-r);
    }
}
struct ColumnUnion {
    int q,n;
    vector<vector<u64>> cols;
    ColumnUnion(int width,int len):q(width),n(len),cols(q,vector<u64>(3+(n/q)/64)){}
    void add(const vector<int>& X,const vector<int>& Y,int base) {
        if(X.empty()||Y.empty())return;
        test(base>=0&&u64(base)+X.back()+u64(q)*Y.back()<u64(n),"sumset outside range");
        vector<u64> upper(1+Y.back()/64);
        for(int y:Y)upper[y/64]|=u64(1)<<(y%64);
        for(int x:X) {
            int v=x+base;
            shifted(cols[v%q].data(),upper,v/q);
        }
    }
    vector<u64> flatten() const {
        vector<u64> ans((n+63)/64);
        for(int a=0;a<q;++a){
            const auto& col=cols[a];
            for(size_t j=0;j<col.size();++j){
                u64 m=col[j];
                while(m) {
                    int index=int(j*64+__builtin_ctzll(m))*q+a;
                    assert(index<n);
                    ans[index/64]|=u64(1)<<(index%64);m&=m-1;
                }
            }
        }
        return ans;
    }
};
struct Circular {
    int T;vector<u64> pos;
    explicit Circular(int T):T(T),pos(T/64+5){}
    void lift(const vector<u64>& support,int offset,int stride) {
        test(0<=offset&&offset<stride&&stride>0&&T%stride==0,"period lifting");
        if(pos.size()<(size_t)T/64+support.size()+4)pos.resize(T/64+support.size()+4);
        for(u64 i=offset;i<u64(T);i+=stride)shifted(pos.data(),support,small(i));
    }
    bool at(u64 i)const {return (size_t)i/64<pos.size()&&(pos[i/64]>>(i%64)&1);}
    bool covers(u64 i)const{return at(i)||at(i+T);}
    int check(bool detail=false) const {
        int gaps=0;
        // Test one representative for each pair {z,-z}.
        for(int i=0;i<=T/2;++i) {
            int j=i==0?0:T-i;
            if(covers(i)||covers(j))continue;
            if(detail&&gaps<8)std::cerr<<"missing "<<i<<"\n";
            gaps+=1+(i!=j);
        }
        return gaps;
    }
};
int H(int p,int k) {int v=1;while(v*p<=k)v*=p;return v;}
int portion(int p,int n) {int v=1;while(n%p==0){v*=p;n/=p;}return v;}
#include "pick.hpp"
struct Block {
    int k,P,T,maskall;
    int cap[13]{};
    vector<int> divs[13];
    Circular circle;
    Families polys;
    long long stages=0,combined=0;
    Block(int k,int P,int C):k(k),P(P),T(P*C),maskall((1<<k)-1),circle(T) {
        for(int i=0;i<k;++i){
            cap[i]=1;
            for(int j=0;j<k;++j)if(i!=j)cap[i]*=std::abs(j-i);
            for(int d=1;d<=cap[i]/d;++d)if(cap[i]%d==0){
                divs[i].push_back(d);
                if(cap[i]/d!=d)divs[i].push_back(cap[i]/d);
            }
            std::sort(divs[i].begin(),divs[i].end());
        }
    }
    vector<int> required(int r) const {
        vector<int> d(k,1);
        for(int p:{2,3,5,7,11})if(p<k){
            int g=std::gcd(P,H(p,k));
            for(int i=0;i<k;++i)if((r+i)%g==0)d[i]*=portion(p,cap[i]);
        }
        return d;
    }
    // If k=13, the center is handled explicitly while all other coefficients
    // are multiples of seven. Scale every residue by the inverse of seven.
    bool row(int S,int R,int q,int mask,int limit) {
        test(0<=R&&R<P&&S>=k&&S<=cap[0]&&T%(P*S)==0&&q>0&&limit>=0&&mask>=0&&mask<=maskall,"row inputs");
        int denom=k==13?7:1,center=k==13?6:-1;
        int inv=1;
        if(k==13){
            test(!(mask>>6&1),"center in a group");
            while((1LL+1LL*inv*T)%7!=0)++inv;
            inv=int((1LL+1LL*inv*T)/7);
            test((7LL*inv)%T==1,"inverse");
        }
        int c0=S%denom;
        int offset=int((1LL*S*R+std::max(0,center)*c0)*inv%(P*S));
        // Reducing R*S before multiplication is unnecessary for the fixed data.
        auto d=required(R);
        int base=0,Z=0;
        vector<Factor> lo,hi;vector<int> singles;
        for(int i=0;i<k;++i){
            if(i==center){
                for(int c:divs[i])if(c%d[i]==0&&c<=S&&c%denom==c0)singles.push_back(c);
                continue;
            }
            bool low=(mask>>i)&1;
            int b=denom*(low?1:q);
            long long m=std::lcm((long long)b,(long long)d[i]);
            if(cap[i]%m||m>S-base)return false;
            base+=m; Z+=i*m;
            int degree=low?limit:S/b;
            Factor f{i,{}};
            for(int v:divs[i])if(v%m==0&&v<=S&&(v-m)/b<=degree)f.values.push_back((v-m)/b);
            test(!f.values.empty()&&f.values.front()==0,"empty menu");
            (low?lo:hi).push_back(std::move(f));
        }
        if(center<0)singles.push_back(0);
        // In the supplied length-13 plan, the unscaled limit is per
        // position. Its aggregate allowance is twice that number.
        int total_cap=k==13?2*limit:limit;
        vector<std::tuple<int,int,int>> cases;
        std::set<int> xneed,yneed;
        for(int c:singles)if(base+c<=S){
            int a=(S-base-c)/denom;
            int w=(Z+std::max(0,center)*(c-c0))/denom;
            for(int x=a%q;x<=std::min(a,total_cap);x+=q){
                int y=(a-x)/q;
                xneed.insert(x);yneed.insert(y);cases.emplace_back(x,y,w);
            }
        }
        if(cases.empty())return false;
        std::map<int,vector<int>> X;
        if(k<=11) {
            vector<unsigned char> ok(S+1);
            for(int x:xneed)ok[x]=1;
            vector<vector<int>> buf(S+1);
            auto walk=[&](auto&& self,int j,int x,int u)->void{
                if(j==(int)lo.size()){
                    if(ok[x])buf[x].push_back(u);
                    return;
                }
                for(int v:lo[j].values){
                    if(x+v>S-base)break;
                    self(self,j+1,x+v,u+lo[j].site*v);
                }
            };
            walk(walk,0,0,0);
            for(int x:xneed)if(!buf[x].empty()){
                auto& z=buf[x];
                std::sort(z.begin(),z.end());
                z.erase(std::unique(z.begin(),z.end()),z.end());
                X[x]=std::move(z);
            }
        }else X=polys.run(lo,xneed);
        if(X.empty())return false;
        auto Y=polys.run(hi,yneed);
        if(Y.empty())return false;
        ColumnUnion out(q,(k-1)*S/denom+1);
        for(auto [x,y,w]:cases)if(X.count(x)&&Y.count(y)){
            capture(S,R,q,mask,base,w,x,y,X[x],Y[y]);
            ++combined;
        }
        ++stages;
        (void)offset;
        return true;
    }
    void finish() const {
        int holes=circle.check(true);
        std::cerr<<"k "<<k<<" period "<<T<<" grids "<<stages<<" products "<<combined<<" gaps "<<holes<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<"\n";
        if(holes>0)throw std::runtime_error("positive or reflected cover incomplete");
        std::cout<<"PASS "<<k<<'\n';
    }
};
#include <cmath>
struct Candidate {int mask;double score;};
vector<Candidate> masks(Block& b,int R,int q,int S,int limit,int lowcount,int variant){
    auto d=b.required(R);
    vector<Candidate> results;
    int cutoff=1200;
    for(int mask=0;mask<4096;++mask)if((mask&96)==96&&__builtin_popcount(mask)==lowcount){
       long long base=0;double low=0,hi=0,hs=0,ls=0;
       int hfree=0,lfree=0;bool ok=true;
       for(int i=0;i<12;++i){
         bool small=mask>>i&1;
         long long m=std::lcm((long long)d[i],small?1LL:(long long)q);
         base+=m;
         if(base>S||b.cap[i]%m){ok=false;break;}
         int choices=0;
         for(int x:b.divs[i])if(x<=S&&x%m==0&&(!small||x-m<=limit))++choices;
         if(!choices){ok=false;break;}
         if(small){low+=std::log2(choices);ls+=std::log2(1+m);if(choices>1)++lfree;}
         else {hi+=std::log2(choices);hs+=std::log2(1+m/q);if(choices>1)++hfree;}
       }
       if(!ok||hfree<2||lfree<1)continue;
       double goal=1+(S-base)/q;
       double a=std::log2(goal),g=std::log2(q);
       double score=std::min(low,2*g+7)+std::min(hi,2*a+8)+2*a;
       if(variant==1)score=std::min(low,2*g+10)+std::min(hi,2*a+6)+a;
       if(variant==2)score=low+hi+a;
       if(variant==3)score=std::min(low,2*g+6)+hi+3*a;
       if(variant==4)score=std::min(low,2*g+6)+std::min(hi,2*a+4)+2*a-0.1*(hs+ls);
       if(variant==5)score=std::min(low,2*g+10)+std::min(hi,2*a+4)+3*a-0.15*ls;
       results.push_back({mask,score});
    }
    std::sort(results.begin(),results.end(),[](auto x,auto y){return x.score==y.score?x.mask<y.mask:x.score>y.score;});
    if(results.size()>size_t(cutoff))results.resize(cutoff);
    return results;
}
int main(int argc,char**argv){
   if(argc<9){std::cerr<<"P C q limit nMasks lowcount maxD variant\n";return 1;}
   int P=atoi(argv[1]), C=atoi(argv[2]),q=atoi(argv[3]),limit=atoi(argv[4]),n=atoi(argv[5]),m=atoi(argv[6]),mD=atoi(argv[7]),variant=atoi(argv[8]);
   Block b(12,P,C);
   std::map<pair<int,int>,vector<Candidate>> ms;
   for(int d=1;d<=mD;++d)if(C%d==0)for(int r=0;r<P;++r)if(r<=(2*P-r-11)%P)ms[{d,r}]=masks(b,r,q,C/d,limit,m,variant);
   for(int j=0;j<n;j++){
     for(int d=1;d<=mD;++d)if(C%d==0){
       for(int r=0;r<P;++r)if(r<=(2*P-r-11)%P){
         auto& v=ms[{d,r}];
         if(j<int(v.size()))b.row(C/d,r,q,v[j].mask,limit);
       }
     }
   }
   Picker z(P,C,q);z.run();
}
