// Select a smaller family of certified moment intervals. This program can
// discard arbitrary intervals, so the resulting list must be rechecked.
// All selection scores influence order only.
#include "poly.hpp"
#include <iomanip>
using namespace audit;
using Interval=pair<u64,u64>;
struct Src {
    u64 a,b;
    bool used=false;
};
struct Arc {
    u64 a,b;
    unsigned src;
};
struct Row{
    string prefix;
    size_t begin,end;
};
struct Bins {
    vector<Arc> arcs;
    u64 length=0;
    void put(u64 p,u64 a,u64 b,unsigned id){
        test(a<b&&b-a<=p,"bad source arc");
        u64 x=a%p,y=x+(b-a);
        if(y>p){arcs.push_back({x,p,id});arcs.push_back({0,y-p,id});}
        else arcs.push_back({x,y,id});
    }
    void putReflected(u64 p,u64 a,u64 b,unsigned id){
        put(p,a,b,id);
        u64 r=(1+p-b%p)%p;
        put(p,r,r+(b-a),id);
    }
    void prepare(){
        std::sort(arcs.begin(),arcs.end(),[](auto x,auto y) {
            if(x.a!=y.a)return x.a<y.a;
            if(x.b!=y.b)return x.b>y.b;
            return x.src<y.src;
        });
        size_t n=0;u64 end=0;
        for(auto v:arcs)if(v.b>end){
            length+=v.b-std::max(end,v.a);
            arcs[n++]=v;end=v.b;
        }
        arcs.resize(n);
    }
    void apply(u64 p,vector<Interval>& gaps,vector<Interval>& out,vector<Src>& sources){
        if(arcs.empty()||gaps.empty())return;
        out.clear();
        for(auto [l,r]:gaps){
            u64 u=l;
            while(u<r){
                u64 x=u%p,off=u-x;
                auto it=std::upper_bound(arcs.begin(),arcs.end(),x,[](auto x,auto a){return x<a.a;});
                if(it!=arcs.begin()&&(it-1)->b>x){
                    auto& run=*(it-1);
                    sources[run.src].used=true;
                    u=off+run.b;
                }else{
                    u64 first=off+(it==arcs.end()?p+arcs[0].a:it->a);
                    test(first>u,"stalled");
                    out.push_back({u,std::min(r,first)});
                    u=first;
                }
            }
        }
        out.swap(gaps);
    }
};
struct Periodic{
    std::map<int,Bins> levels;
    long double density=0;
    void prepare(u64 p){
        unsigned i=0;
        for(auto& [_,b]:levels){
            b.prepare();
            density+=((long double)b.length/p)/(1+i++);
        }
    }
};
u64 lcm64(u64 x,u64 y){return to64(u128(x/std::gcd(x,y))*y);}
u64 measure(const vector<Interval>& gaps){
    u64 n=0,prev=0;
    for(auto [a,b]:gaps){test(prev<=a&&a<b,"bad output gaps");n+=b-a;prev=b;}
    return n;
}
struct Family{
    vector<Src> sources;
    vector<Row> rows;
    std::map<u64,Periodic> strides;
    std::set<int> indices;
    u64 period=1;
    void load(string name,size_t limit){
        std::ifstream in(name);
        string line;
        while(std::getline(in,line)){
            std::istringstream ss(line);unsigned n,m;u64 p,s;
            test(bool(ss>>n>>p>>s>>m)&&n==1+rows.size()&&m>=1&&m<10000&&p>0&&s>0,"bad row");
            vector<u64> starts(m);
            for(auto& r:starts)test(bool(ss>>r)&&r<p,"bad start");
            u64 d=to64(u128(p)*s);
            period=lcm64(period,d);
            test(period<=u64(INT64_MAX),"unsupported period");
            std::ostringstream pref;
            pref<<n<<' '<<p<<' '<<s<<' '<<m;
            for(auto r:starts)pref<<' '<<r;
            vector<Interval> list;u64 a,b;
            while(ss>>a){test(bool(ss>>b)&&a<b&&b-a<=d,"bad interval");list.emplace_back(a,b);}
            test(!list.empty()&&ss.eof(),"empty or unreadable row");
            std::sort(list.begin(),list.end(),[](auto x,auto y){
                u64 a=x.second-x.first,b=y.second-y.first;
                return a==b?x.first<y.first:a>b;
            });
            if(limit&&list.size()>limit)list.resize(limit);
            Row row{pref.str(),sources.size(),sources.size()+list.size()};
            for(unsigned j=0;j<list.size();++j){
                int key=j?32-__builtin_clz(j):0;
                indices.insert(key);
                auto& bins=strides[d].levels[key];
                unsigned id=sources.size();
                auto [x,y]=list[j];
                sources.push_back({x,y,false});
                for(u64 r:starts){
                    u64 first=to64(u128(r)*s+x),last=to64(u128(r)*s+y);
                    bins.putReflected(d,first,last,id);
                }
            }
            rows.push_back(std::move(row));
        }
        test(!rows.empty(),"no rows");
        for(auto& [p,bands]:strides)bands.prepare(p);
        std::cerr<<"rows "<<rows.size()<<" intervals "<<sources.size()<<" strides "<<strides.size()
                 <<" period "<<period<<" loaded CPU "<<double(clock())/CLOCKS_PER_SEC<<"\n";
    }
    bool select(){
        vector<Interval> gaps{{0,1}},out;
        u64 d=1;
        std::set<u64> pending;
        for(auto& item:strides)pending.insert(item.first);
        while(!pending.empty()&&!gaps.empty()){
            std::set<u64> next;
            for(u64 p:pending)next.insert(lcm64(p,d));
            long double best=-1;
            u64 D=0;
            for(u64 x:next){
                long double density=0;
                for(u64 p:pending)if(x%p==0)density+=strides[p].density;
                long double score=density*density/(x/d);
                if(d==1)score=strides[x].density;
                if(score>best){best=score;D=x;}
            }
            test(D>=d&&D%d==0&&period%D==0,"invalid ladder");
            if(d==1)gaps={{0,D}};
            else{
                u64 freq=D/d;
                test(freq*gaps.size()<=12000000,"memory guard on period lift");
                auto n=gaps.size();gaps.reserve(n*freq);
                for(u64 off=d;off<D;off+=d)for(size_t i=0;i<n;++i)
                    gaps.emplace_back(gaps[i].first+off,gaps[i].second+off);
            }
            d=D;
            vector<u64> ready;
            for(u64 p:pending)if(d%p==0)ready.push_back(p);
            test(!ready.empty(),"no active stride");
            std::sort(ready.begin(),ready.end(),[&](u64 p,u64 q){
                auto x=strides[p].density,y=strides[q].density;
                return x==y?p<q:x>y;
            });
            for(int index:indices)for(u64 p:ready){
                auto& levels=strides[p].levels;
                if(levels.count(index))levels[index].apply(p,gaps,out,sources);
            }
            for(u64 p:ready)pending.erase(p);
            std::cerr<<"period "<<d<<" gaps "<<gaps.size()<<" volume "<<measure(gaps)<<" CPU "<<double(clock())/CLOCKS_PER_SEC<<"\n";
        }
        return gaps.empty();
    }
    void save(string name){
        std::ofstream out(name);
        int kept=0,spare=0;
        size_t maximum=0;
        for(auto& row:rows){
            int count=0;
            for(size_t i=row.begin;i<row.end;i++)if(sources[i].used)++count;
            if(!count)++spare;
            kept+=count;
            maximum=std::max(maximum,size_t(count));
            out<<row.prefix;
            for(size_t i=row.begin;i<row.end;i++)if(sources[i].used)
                out<<' '<<sources[i].a<<' '<<sources[i].b;
            out<<'\n';
        }
        out.close();test(bool(out),"failed save");
        std::cerr<<"retained "<<kept<<" of "<<sources.size()<<" max "<<maximum<<" rows with no role "<<spare<<" CPU "<<double(clock())/CLOCKS_PER_SEC<<"\n";
    }
};
int main(int argc,char**argv){
    try{
        test(argc>=3,"usage: prune rows compact [maximum]");
        Family f;
        f.load(argv[1],argc>=4?std::stoul(argv[3]):0);
        if(!f.select()){std::cerr<<"incomplete\n";return 2;}
        f.save(argv[2]);
        return 0;
    }catch(std::exception&e){std::cerr<<e.what()<<'\n';return 1;}
}
