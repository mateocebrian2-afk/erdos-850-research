// Exhaustive superset for SYMMETRIC_GAP.md. Build with GMP and C++17.
#include <gmpxx.h>
#include <cassert>
#include <iostream>
#include <vector>
#include <algorithm>
std::vector<mpz_class> small;
std::vector<int> degrees;
using Z=mpz_class;
const Z one=1, initial=one<<242;
long long rows=0, intervals=0, tested=0, exact=0, placed=0;
Z power(const Z& t, unsigned n){
    Z u; mpz_pow_ui(u.get_mpz_t(),t.get_mpz_t(),n); return u;
}
void row(const Z& Q, const Z& R){
    ++rows;
    Z denom=Q-2;
    if(denom<1)denom=1;
    Z width=2*(R-1)/denom, low=R-width, high=R+width;
    if(low<16)low=16;
    auto test=[&](const Z& U){
        if(U==R) return;
        ++tested;
        Z gap=abs(U-R);
        if((2*(R-1))%gap!=0)return;
        ++exact;
        for(int j=0;j<3;j++)for(int i=0;i<3;i++)if(i!=j){
            Z num=(j-i)*(R-1), den=U-R;
            if(num%den!=0)continue;
            Z x=num/den-i;
            if(x<=0 || (x+j)%Q!=0)continue;
            ++placed;
            std::cout<<"unresolved "<<R<<" "<<U<<" "<<Q<<" "<<x<<"\n";
        }
    };
    // For zero excess on side two, t=q^w divides the lower entry.
    Z z; mpz_root(z.get_mpz_t(),R.get_mpz_t(),4);
    for(Z t=z+6;t>=2 && t>=z-6;--t)test(power(t,4));
    auto it=std::lower_bound(small.begin(),small.end(),low);
    for(;it!=small.end() && *it<=high;++it)test(*it);
    // For t>4096 we need only 17..20 in the initial range,
    // or 1<=n<=7, f<13n in the product range.
    for(int b:degrees){
        if(high<=(one<<(12*b)))break;
        ++intervals;
        Z t;
        mpz_root(t.get_mpz_t(),high.get_mpz_t(),b);
        for(;t>4096;--t){
            Z U=power(t,b);
            if(U<low)break;
            test(U);
        }
    }
}
int main(){
    // Degree superset. In the product range b=n+16f<209n.
    for(int b=17;b<209*7;++b)
        if(b<=20 || (1<=b%16 && b%16<=7 && b<209*(b%16)))degrees.push_back(b);
    std::vector<bool> composite(65537,false);
    for(int p=2;p<=65536;++p){
        if(composite[p])continue;
        for(int j=p+p;j<=65536;j+=p)composite[j]=true;
    }
    for(int pass=0;pass<2;++pass){
        for(int p=2;p<=(pass==0?4096:65536);++p){
            if(composite[p])continue;
            const Z limit=one<<((!pass || p==2)?87:47);
            // 49d<13v implies m=4v-15d>v/49.
            const Z end=power(limit,49);
            Z Q=1;
            for(int v=1;;++v){
                Q*=p;
                if(Q>=end)break;
                int d=(13*v-1)/49;
                Z R=power(Q,4)*power(p,d);
                for(;d>=0;--d,R/=p){
                    bool short_row=power(p,4*v-15*d)<limit;
                    if(short_row || (d>0 && R<initial)){
                        if(pass)row(Q,R);
                        else if(d>0)small.push_back(R);
                    }
                    if(!short_row && Q>=initial)break;
                }
            }
        }
        if(!pass)std::sort(small.begin(),small.end());
    }
    std::cout<<"table "<<small.size()<<" degrees "<<degrees.size()<<"\n";
    std::cout<<"rows "<<rows<<" degree tests "<<intervals<<" candidate tests "<<tested
             <<" exact double divisions "<<exact<<" placements "<<placed<<"\n";
    return placed!=0;
}
