// Necessary conditions from two ratios. Build with GNU C++17 and GMP.
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
#include <vector>
using Z = mpz_class;
const Z one = 1;
Z power(const Z& t, unsigned b){
    Z v;
    mpz_pow_ui(v.get_mpz_t(),t.get_mpz_t(),b);
    return v;
}
struct Power { Z u,t; unsigned b; };
struct Search {
    unsigned bits,degree,cut;
    Z limit;
    std::vector<Power> table;
    long long rows=0,trials=0,divisions=0,hits=0;
    Search(unsigned height,unsigned deg,unsigned threshold):
        bits(height),degree(deg),cut(threshold),limit(one<<height){
        for(Z t=3; ; t+=2){
            Z u=power(t,cut);
            if(u>=limit)break;
            for(unsigned b=cut;u<limit;u*=t,++b)table.push_back({u,t,b});
        }
        std::sort(table.begin(),table.end(),[](const Power& a,const Power& b){return a.u<b.u;});
    }
    void row(unsigned p,unsigned a,const Z& r){
        ++rows;
        Z width=2*(r-1)/std::max(1,int(p)-2), high=r+width,low=r-width;
        auto test=[&](const Z& u,const Z& t,unsigned b){
            if(u==r || u>=limit || u<low || u>high || t==p)return;
            ++trials;
            Z gap=abs(r-u);
            if(gap==1)return; // treated by the third position in the note
            if(2*(r-1)%gap!=0)return;
            ++divisions;
            // Multiplying a valid distance-one solution by two preserves both divisibilities.
            if((2*(r-1)/gap)%t!=0 || (2*(u-1)/gap)%p!=0)return;
            ++hits;
            std::cout<<"unresolved "<<p<<" "<<a<<" "<<t<<" "<<b<<"\n";
        };
        for(unsigned b=1;b<cut && b<=degree;++b){
            Z z;
            mpz_root(z.get_mpz_t(),r.get_mpz_t(),b);
            for(Z t=z+6;t>=3 && t>=z-6;--t){
                if(mpz_odd_p(t.get_mpz_t()))test(power(t,b),t,b);
            }
        }
        auto it=std::lower_bound(table.begin(),table.end(),low,
                    [](const Power& a,const Z& v){return a.u<v;});
        for(;it!=table.end() && it->u<=high;++it)test(it->u,it->t,it->b);
    }
    bool run(unsigned minimum){
        if(!minimum){
            for(unsigned a=1;a<bits;++a)row(2,a,one<<a);
        }else{
            unsigned end=1u<<((bits+minimum-1)/minimum);
            std::vector<bool> composite(end,false);
            for(unsigned p=3;p<end;p+=2){
                if(composite[p])continue;
                if(p<=end/p)for(unsigned j=p*p;j<end;j+=2*p)composite[j]=true;
                Z r=power(p,minimum);
                for(unsigned a=minimum;a<=degree && r<limit;++a,r*=p)row(p,a,r);
            }
        }
        std::cout<<"bits "<<bits<<" rows "<<rows<<" tests "<<trials
                 <<" divisions "<<divisions<<" survivors "<<hits<<std::endl;
        return hits!=0;
    }
};
int main(){
    bool fail=Search(36,3,4).run(2);
    fail|=Search(60,5,6).run(4);
    fail|=Search(132,132,8).run(6);
    fail|=Search(360,360,20).run(19);
    fail|=Search(480,480,30).run(0);
    return fail;
}
