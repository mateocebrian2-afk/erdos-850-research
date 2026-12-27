// Erdős 850. Integer-only sieve for the odd radical of a two-prime U/V.
// Build with g++ -O3 -std=c++17 -fopenmp check_crossed_primes.cpp -o /tmp/cross
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using u32=uint32_t;
using u64=uint64_t;
using wide=__uint128_t;
constexpr u64 B=1ull<<34;
constexpr u32 block=1u<<20, A=1u<<21, ngrid=1u<<16;
constexpr u64 scale=1ull<<63;
std::array<u64,ngrid+1> table;
std::vector<u32> primes;
std::vector<u64> logs;

u64 mul(u64 a,u64 b) {return (wide(a)*b)>>63;}
void setup(){
    // log(1+i/65536) via 32 positive terms in 2 atanh(i/(131072+i)).
    for(u32 i=0;i<=ngrid;i++){
        u64 z=wide(i)*scale/(2*ngrid+i),z2=mul(z,z),t=z,v=0;
        for(u32 j=1;j<=63;j+=2){
            v+=2*(t/j);
            t=mul(t,z2);
        }
        assert(v<scale);
        table[i]=v;
    }
}
// Return an approximation to 2^58 log(n), with error <256 units.
u64 integer_log(u64 n){
    u32 k=63-__builtin_clzll(n);
    u64 y=u64(n)<<(34-k),i=(y>>18)-ngrid,base=(ngrid+i)<<18;
    assert(i<ngrid && base<=y && y-base<(1u<<18));
    u64 z=wide(y-base)*scale/base,z2=mul(z,z);
    wide v=wide(k)*table[ngrid]+table[i]+z-z2/2+mul(z,z2)/3;
    return v>>5;
}
u64 power(u64 x,u64 n,u64 p){
    u64 y=1;
    while(n){
        if(n&1)y=wide(y)*x%p;
        x=wide(x)*x%p;
        n>>=1;
    }
    return y;
}
struct Count{
    u64 primes=0,pairs=0,close=0,small=0,one=0,two=0,last=0;
    void add(const Count &c){
        primes+=c.primes;pairs+=c.pairs;close+=c.close;small+=c.small;
        one+=c.one;two+=c.two;last+=c.last;
    }
};
bool large(u64 p,u64 a){
    wide v=1;
    while(a-- && v<=(1ull<<52))v*=p;
    return v>(1ull<<52);
}
void examine(u64 p,u64 q,u64 x,u64 y,Count& c){
    // Euclidean remainders for convergents b/a of x/y, where x<y.
    c.pairs++;
    u64 a0=0,b0=1,a=1,b=0;
    while(a<A){
        if(b && x<=(1ull<<33)){
            c.close++;
            u64 e=std::max(a*(63-__builtin_clzll(p)),b*(63-__builtin_clzll(q)))/5;
            u64 allowance=256*(a+b);
            if(e>58)allowance+=3;
            else allowance+=3ull<<(58-std::max<u64>(27,e));
            if(x<=allowance){
                c.small++;
                u64 w=power(p,a,q);
                bool one=false,two=false;
                for(u64 g:{1ull,2ull,4ull}){
                    if(g*w%q!=4%q)continue;
                    one=true;
                    if(p==2 || g*power(q,b,p)%p==4%p)two=true;
                }
                c.one+=one;c.two+=two;
                if(two && large(p,a) && large(q,b)){
                    c.last++;
                    #pragma omp critical
                    std::cout<<"UNRESOLVED "<<p<<" "<<q<<" "<<a<<" "<<b<<"\n";
                }
            }
        }
        if(!x)break;
        u64 h=y/x;
        if(h>=A || a0+h*a>=A)break;
        u64 t=y-h*x;y=x;x=t;
        t=a0+h*a;a0=a;a=t;
        t=b0+h*b;b0=b;b=t;
        assert(b<=a);
    }
}
int main(){
    setup();
    std::vector<bool> sieve(131073,true);
    for(u32 p=2;p<=131072;p++)if(sieve[p]){
        primes.push_back(p);logs.push_back(integer_log(p));
        for(u64 j=u64(p)*p;j<=131072;j+=p)sieve[j]=false;
    }
    std::vector<Count> results(B/block);
    #pragma omp parallel for schedule(dynamic,1)
    for(int id=0;id<int(B/block);id++){
        u64 lo=u64(id)*block,hi=lo+block;
        std::vector<unsigned char> ok(block/2,1);
        for(u64 p:primes){
            if(p==2)continue;
            if(p*p>=hi)break;
            u64 j=std::max(p*p,((lo+p-1)/p)*p);
            if(!(j&1))j+=p;
            for(;j<hi;j+=2*p)ok[(j-lo)/2]=0;
        }
        Count c;
        for(u32 j=0;j<block/2;j++)if(ok[j]){
            u64 q=lo+2*j+1;
            if(q<3)continue;
            c.primes++;
            u64 y=integer_log(q);
            u64 top=B/q;
            for(size_t i=0;i<primes.size();i++){
                u32 p=primes[i];
                if(p>=q || (p>2 && p>top))break;
                examine(p,q,logs[i],y,c);
            }
        }
        results[id]=c;
    }
    Count c;
    for(const auto& r:results)c.add(r);
    std::cout<<"Odd radical limit: "<<B<<"\nOdd primes: "<<c.primes
             <<"\nPrime pairs: "<<c.pairs<<"\nConvergents passing first bound: "<<c.close
             <<"\nAfter height bound: "<<c.small<<"\nAfter larger prime test: "<<c.one
             <<"\nAfter both prime tests: "<<c.two<<"\nAfter lower size test: "<<c.last<<"\n"<<std::flush;
    assert(c.last==0);
}
