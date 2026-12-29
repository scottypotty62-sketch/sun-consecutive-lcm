// Deterministic stress tests against direct set calculations on small cases.
#define SUN_LOCAL_TEST
#include "mixed.cpp"
#undef SUN_LOCAL_TEST
#include <random>

using Set=std::set<int>;
using Map=std::map<int,Set>;
std::mt19937_64 random_engine(29012607);
int sample(int n){assert(n>0);return int(random_engine()%n);}
vector<int> vec(const Set& s){return vector<int>(s.begin(),s.end());}
vector<int> choose(int n,int m,bool with_zero=true){
    Set s;if(with_zero)s.insert(0);
    for(int i=0;i<m;++i)s.insert(sample(n));
    return vec(s);
}
void engine_test(){
    Families multi;Engine single;
    int trials=1400;
    for(int z=0;z<trials;++z){
        int width=sample(7),t=sample(320);
        vector<Factor> f;
        auto sites=choose(22,width,false);
        for(int i:sites)f.push_back({i,choose(280,sample(8))});
        Map s={{0,{0}}};
        for(auto& item:f){
            Map r;
            for(auto& kv:s)for(int a:item.values)if(kv.first+a<=t)
                for(int b:kv.second)r[kv.first+a].insert(b+item.site*a);
            s=std::move(r);
        }
        if(sample(2)&&!s.empty()){
            auto x=s.begin();std::advance(x,sample(s.size()));t=x->first;
        }
        auto wanted=vec(s[t]);
        for(int ord=0;ord<5;++ord)
            test(single.run(f,t,ord)==wanted,"single vs plain sets");
        Set requested;requested.insert(t);
        for(int a:choose(350,12))if(a<=t)requested.insert(a);
        auto out=multi.run(f,requested);
        for(int a:requested)test(out[a]==vec(s[a]),"families vs plain sets");
    }
    std::cout<<"PASS engine tests "<<trials<<" instances, 5 orders and multiple totals\n";
}
void complete_test(){
    int trials=800;
    for(int z=0;z<trials;++z){
        int scale=1+sample(35);
        auto X=choose(220,240,false);
        auto Y=choose(270,80,false);
        Set s,wanted;
        for(int i:X)for(int j:Y)s.insert(i+scale*j);
        for(int v:s)if(v%scale==0){
            bool ok=true;
            for(int u=0;u<scale;++u)if(!s.count(v+u))ok=false;
            if(ok)wanted.insert(v/scale);
        }
        test(complete(X,Y,scale)==vec(wanted),"complete vs all combinations");
        int n=13000;
        auto W=choose(125,160,false);
        auto Z=choose(110,80,false);
        int a=sample(300),b=sample(300);
        ColumnUnion c(scale,n);
        c.add(X,Y,a);c.add(W,Z,b);
        Set direct;
        for(int x:s)direct.insert(x+a);
        for(int i:W)for(int j:Z)direct.insert(b+i+scale*j);
        auto packed=c.flatten();
        test(decode(packed.data(),0,packed.size())==vec(direct),"column join");
        int period=n+sample(1400),copies=1+sample(4),T=period*copies;
        int offset=sample(period);
        Circular circle(T);
        circle.lift(packed,offset,period);
        vector<char> marked(period);
        for(int v:direct)marked[(offset+v)%period]=1;
        int gaps=0;
        for(int i=0;i<T;i++){
            test(circle.covers(i)==bool(marked[i%period]),"cyclic lift");
            if(!marked[i%period]&&!marked[(T-i)%period])++gaps;
        }
        test(gaps==circle.check(),"reflection endpoint");
    }
    std::cout<<"PASS block, column and cyclic tests "<<trials<<" instances\n";
}
int main(){engine_test();complete_test();}
