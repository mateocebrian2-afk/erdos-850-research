// Second check using binary logarithms and the last denominator below the cap.
#include <cstdint>
#include <cassert>
#include <iostream>
#include <vector>
#include <algorithm>
#ifdef NDEBUG
#error Enable assertions
#endif
using Z=uint64_t;
using W=__uint128_t;
constexpr Z bound=Z(1)<<34, cap=Z(1)<<21;
Z binary(Z n){
    int k=63-__builtin_clzll(n);
    Z f=n<<(63-k), v=k;
    for(int i=0;i<58;++i){
        W square=W(f)*f;
        Z bit=square>>127;
        f=square>>(63+bit);
        v=2*v+bit;
    }
    return v;
}
Z modpow(Z n,Z e,Z m){
    Z z=1;
    for(int bit=20;bit>=0;--bit){
        z=W(z)*z%m;
        if((e>>bit)&1)z=W(z)*n%m;
    }
    return z;
}
bool too_small(Z p,Z a){
    Z limit=Z(1)<<52;
    for(;a>0;--a){
        if(p>limit)return false;
        limit/=p;
    }
    return true;
}
bool possible(Z p,Z q,Z x,Z y){
    // Last convergent of y/x with numerator < cap, via continuants.
    Z v=0,u=1,r=y,s=x;
    while(s){
        Z k=r/s;
        if(k>=cap || k*u+v>=cap)break;
        Z t=r-k*s;
        r=s;s=t;
        t=k*u+v;v=u;u=t;
    }
    if(s>(Z(1)<<34))return false;
    Z a=u,b=(W(x)*a+y/2)/y;
    if(!b || b>=cap || too_small(p,a) || too_small(q,b))return false;
    Z e=std::max(a*(63-__builtin_clzll(p)),b*(63-__builtin_clzll(q)))/5;
    Z err=4*(a+b)+5*(Z(1)<<(58-std::min<Z>(58,std::max<Z>(27,e))));
    if(s>err)return false;
    Z h=modpow(p,a,q);
    for(Z g=1;g<=4;g*=2){
        if((h*g+q*2-4)%q)continue;
        if(p!=2 && (modpow(q,b,p)*g+p*2-4)%p)continue;
        return true;
    }
    return false;
}
int main(){
    std::vector<Z> base,logs;
    for(Z i=2;i*i<=bound;i++){
        bool prime=true;
        for(Z p:base){
            if(p*p>i)break;
            if(i%p==0){prime=false;break;}
        }
        if(prime){base.push_back(i);logs.push_back(binary(i));}
    }
    constexpr Z size=Z(1)<<19;
    Z count=0,pairs=0,passed=0;
    #pragma omp parallel for reduction(+:count,pairs,passed) schedule(dynamic,2)
    for(int part=0;part<int(bound/size);part++){
        Z low=size*part,hi=low+size;
        std::vector<char> mark(size,1);
        for(Z p:base){
            if(p*p>=hi)break;
            Z offset=(p-low%p)%p;
            for(Z j=std::max(low+offset,p*p);j<hi;j+=p)mark[j-low]=0;
        }
        for(Z q=std::max<Z>(3,low);q<hi;q++)if(mark[q-low]){
            ++count;
            Z y=binary(q);
            for(size_t i=0;i<base.size() && base[i]<q && (i==0 || base[i]*q<=bound);i++){
                ++pairs;
                passed+=possible(base[i],q,logs[i],y);
            }
        }
    }
    std::cout<<"Odd primes: "<<count<<"\nPrime pairs: "<<pairs<<"\nUnresolved: "<<passed<<std::endl;
    assert(!passed);
}
