#include "poly.hpp"
#include <filesystem>
#include <charconv>
using namespace audit;
namespace fs=std::filesystem;
using Vec=vector<u64>;
Vec parse(string s){
    Vec v;
    std::istringstream in(s);
    string token;
    while (in>>token) {
        u64 x=0;
        auto r=std::from_chars(token.data(),token.data()+token.size(),x);
        test(r.ec==std::errc()&&r.ptr==token.data()+token.size(),"bad integer token");
        v.push_back(x);
    }
    return v;
}
struct Case {
    int k,P; u64 C;
    int primes[8]={2,3,5,7,11,13,17,19};
    u128 bound[22]{},power[22][8]{};
    int H[8]{};
    std::map<u128,vector<int>> cache;
    Engine engine;
    u64 max_s=0;
    std::set<u64> slopes,strides;
    int groups=0,roots=0,intervals=0;
    explicit Case(Vec h) {
        test(h.size()==3,"header columns");
        k=small(h[0]);P=small(h[1]);C=h[2];
        test(14<=k&&k<=22&&P>=1&&P<=1000000&&C>0,"header range");
        to64(u128(P)*C);
        for(int b=0;b<8;b++){
            H[b]=1;
            while(H[b]*primes[b]<=k)H[b]*=primes[b];
        }
        for(int i=0;i<k;i++){
            bound[i]=1;
            for(int j=0;j<k;j++)if(i!=j)bound[i]*=std::abs(i-j);
            for(int b=0;b<8;b++){
                u128 x=bound[i],pp=1;
                while(x%primes[b]==0){x/=primes[b];pp*=primes[b];}
                power[i][b]=pp;
            }
        }
    }
    // Compute exact menus from scratch. Each u>=1 dividing A_i/m_i
    // contributes a normalized excess (u-1)*m_i/b_i.
    Factor factor(int site,int goal,int scale,u64 m) {
        Factor f{site,{0}};
        test(m&&m%scale==0&&bound[site]%m==0,"infeasible bottom");
        const u64 step=m/scale;
        if(step>u64(goal))return f;
        const int last=goal/step+1;
        const u128 div=bound[site]/m;
        auto& list=cache[div];
        if(list.empty()) list.push_back(1);
        // Store ascending accepted divisors through the greatest queried
        // limit inclusive. Entry 0 records that limit.
        for(int z=list[0]+1;z<=last;z++)if(div%z==0)list.push_back(z);
        list[0]=std::max(last,list[0]);
        for(size_t i=1;i<list.size()&&list[i]<=last;++i)f.values.push_back(int(step*(list[i]-1)));
        return f;
    }
    void process(Vec fields,int row,int order,std::ostream& out) {
        if(k<19)fields.insert(fields.begin(),P);
        test(fields.size()>=6,"few fields");
        const int p=small(fields[0]),R=small(fields[1]);
        const u64 S=fields.back();
        test(1<=p&&p<=P&&P%p==0&&R>=0&&R<p,"non-dividing start period or bad representative");
        test(S>0&&C%S==0&&S<=bound[0],"bad slope");
        u64 period=to64(u128(p)*S);
        max_s=std::max(max_s,S);slopes.insert(S);strides.insert(period);
        int q,Q,lo,mid,t=0,y=0,h=0,mask11=0,mask13=0,extra=0;
        if(k>=21){
            test(fields.size()>=13,"short row");
            mask11=small(fields[2]);mask13=small(fields[3]);
            q=small(fields[4]);Q=small(fields[5]);lo=small(fields[6]);mid=small(fields[7]);
            t=small(fields[8]);y=small(fields[9]);h=small(fields[10]);extra=small(fields[11]);
            test(extra<=k&&fields.size()==size_t(13+2*extra),"optional pairs");
        }else{
            test(fields.size()==6,"wrong legacy field count");
            q=Q=small(fields[2]);lo=small(fields[3]);mid=0;
        }
        test(q>0&&Q>0&&Q%q==0&&Q<=100000000&&(lo&mid)==0&&((lo|mid)>>k)==0,"bad scale or mask");
        test(mask11<(1<<11)&&mask13<(1<<13),"class mask extraneous bits");
        int split=(mask11?11:1)*(mask13?13:1);
        test(p%split==0&&R<p/split,"bad reduced class");
        vector<int> starts;
        for(int r=R;r<p;r+=p/split) {
            if (mask11&&!(mask11>>((p-r)%11)&1))continue;
            if (mask13&&!(mask13>>((p-r)%13)&1))continue;
            starts.push_back(r);
        }
        test(!starts.empty(),"empty class list");
        roots+=starts.size();
        u64 req[22]{};
        int group[22]{};
        for(int i=0;i<k;i++) {
            u128 need=1;
            for(int b=0;b<8&&primes[b]<k;++b) {
                const int g=std::gcd(p,H[b]);
                for(int r:starts)if((r+i)%g==0){need*=power[i][b];break;}
            }
            req[i]=to64(need);
            group[i]=((lo>>i)&1)?0:((mid>>i)&1)?1:2;
        }
        for(int e=0;e<extra;++e){
            const int i=small(fields[12+2*e]);const u64 x=fields[13+2*e];
            test(i<k&&x>0&&x%req[i]==0&&bound[i]%x==0,"invalid extra divisor");
            req[i]=x;
        }
        u128 base=0, W=0;
        int scale[3]={1,q,Q};
        for(int i=0;i<k;i++){
            const int c=scale[group[i]];
            req[i]=to64(u128(req[i]/std::gcd(req[i],u64(c)))*c);
            test(req[i]&&bound[i]%req[i]==0,"row bottom does not divide cap");
            base+=req[i];W+=u128(i)*req[i];
        }
        test(base<=S,"baseline above slope");
        if(k<=20) {
            t=small((S-base)%q+u128(fields[4])*q);
            test(base+t<=S,"low total beyond slope");
            h=small((S-base-t)/Q);
        }
        test(base+t+u128(q)*y+u128(Q)*h==S,"slope identity failed");
        int target[3]={t,y,h};
        vector<Factor> factors[3];
        for(int b:target)test(b<=20000,"increment outside resource guard");
        for(int i=0;i<k;i++){
            int g=group[i];
            factors[g].push_back(factor(i,target[g],scale[g],req[i]));
        }
        vector<int> m[3];
        for(int g=0;g<3;++g) {
            if(target[g]>0)++groups;
            m[g]=engine.run(std::move(factors[g]),target[g],order);
            test(!m[g].empty(),"normalized moments empty");
        }
        auto z=mid==0?complete(m[0],m[2],Q):complete(complete(m[0],m[1],q),m[2],Q/q);
        test(!z.empty(),"no certified blocks");
        vector<pair<u64,u64>> runs;
        for(size_t a=0;a<z.size();) {
            size_t b=a+1;
            while(b<z.size()&&z[b]==z[b-1]+1)++b;
            const u64 left=to64(W+u128(Q)*z[a]),right=to64(W+u128(Q)*(z[b-1]+1));
            test(left<right&&right<=u128(k-1)*S,"moment outside open slope bound");
            runs.emplace_back(left,right);
            a=b;
        }
        // Supply the longest certified intervals. A second program will recompute
        // total coverage, reflection, period changes and interval joins.
        // This filtering rule can only remove proved intervals.
        if(runs.size()>12) {
            std::partial_sort(runs.begin(),runs.begin()+12,runs.end(),[](auto a, auto b){
                if(a.second-a.first==b.second-b.first)return a.first<b.first;
                return a.second-a.first>b.second-b.first;
            });
            runs.resize(12);
            std::sort(runs.begin(),runs.end());
        }
        intervals+=runs.size();
        out<<row<<' '<<p<<' '<<S<<' '<<starts.size();
        for(int r:starts)out<<' '<<r;
        for(auto ab:runs)out<<' '<<ab.first<<' '<<ab.second;
        out<<'\n';test(bool(out),"output failed");
    }
};
int main(int argc,char** argv){
    int line=0;
    try{
        test(argc>=3,"usage: rows DATA.tsv OUT.txt [ORDER] [FIRST] [LAST]");
        const int order=argc>=4?std::stoi(argv[3]):0;
        const int first=argc>=5?std::stoi(argv[4]):1, last=argc>=6?std::stoi(argv[5]):INT32_MAX;
        const fs::path name(argv[1]);std::ifstream src(name);
        string s;test(bool(std::getline(src,s)),"header unreadable");
        Case c(parse(s));
        std::ofstream out(argv[2]);
        for(int file=1;;file++){
            while(std::getline(src,s)){
                auto fields=parse(s);
                if(fields.empty())continue;
                ++line;
                if(line<first)continue;
                c.process(fields,line,order,out);
                if((line-first+1)%500==0){
                    out.flush();
                    std::cerr<<"line "<<line<<" intervals "<<c.intervals<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<"s\n";
                }
                if(line>=last)break;
            }
            if(line>=last||file>=5||c.k!=21)break;
            src.close();
            src.open(name.parent_path()/(name.stem().string()+"-00"+std::to_string(file+1)+".tsv"));
            test(bool(src),"missing continuation");
        }
        out.close();test(bool(out),"close failed");
        std::cerr<<"k="<<c.k<<" processed="<<(line-first+1)<<" roots="<<c.roots<<" intervals="<<c.intervals
                 <<" groups="<<c.groups<<" max_slope="<<c.max_s<<" slopes="<<c.slopes.size()
                 <<" strides="<<c.strides.size()<<" cpu="<<double(clock())/CLOCKS_PER_SEC<<"\n";
        return 0;
    }catch(std::exception& e){std::cerr<<"ERROR line "<<line<<": "<<e.what()<<"\n";return 1;}
}
