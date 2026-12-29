// Optional accelerator for the Python checker's sum-and-moment calculation.
// Input comprises only a target sum and finite lists of allowed increments.
// The coverage calculation and all number-theoretic checks remain in Python.
#include <algorithm>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <vector>

struct Column {
    int position;
    std::vector<int> increments;
};
void require(bool value){
    if(!value)throw std::runtime_error("Invalid input");
}
mpz_class calculate(std::vector<Column>& columns,int target){
    // reachable[j][s] records whether the remaining positions, starting at j,
    // can realize sum s without any restriction on their first moment.
    int m=int(columns.size());
    std::vector<std::vector<char>> reachable(m+1,std::vector<char>(target+1,0));
    reachable[m][0]=1;
    for(int j=m-1;j>=0;--j)
        for(int x:columns[j].increments)
            for(int s=x;s<=target;s++)
                reachable[j][s]|=reachable[j+1][s-x];

    std::vector<mpz_class> states(target+1);
    states[0]=1;
    mpz_class shifted;
    for(int j=0;j<m;j++){
        std::vector<mpz_class> stage(target+1);
        for(int b=0;b<=target;b++){
            if(!reachable[j+1][target-b])continue;
            for(int x:columns[j].increments){
                if(x>b)break;
                if(states[b-x]==0)continue;
                mpz_mul_2exp(shifted.get_mpz_t(),states[b-x].get_mpz_t(),x*columns[j].position);
                stage[b]|=shifted;
            }
        }
        states.swap(stage);
    }
    return states[target];
}
int main(){
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    int m,target;
    while(std::cin>>m>>target){
        require(1<=m && m<=24 && target>=0 && target<=6000);
        std::vector<Column> columns(m);
        for(Column& c:columns){
            int length;
            require(bool(std::cin>>c.position>>length));
            require(0<=c.position && c.position<24 && 1<=length && length<=target+1);
            c.increments.resize(length);
            for(int& x:c.increments){
                require(bool(std::cin>>x));
                require(0<=x && x<=target);
            }
            require(std::is_sorted(c.increments.begin(),c.increments.end()));
        }
        auto bits=calculate(columns,target);
        std::cout<<bits.get_str(16)<<'\n'<<std::flush;
    }
    return 0;
}
