// Two pure prime-power ratios, with no restriction on the remaining ratio.
// C++17 and GMP. Run with assertions enabled.
#include <gmpxx.h>
#include <cassert>
#include <algorithm>
#include <iostream>
#include <numeric>
#include <vector>
#include <cstdint>
using namespace std;
using Z=mpz_class;
using U=unsigned long;
using W=__uint128_t;
static_assert(sizeof(U)==8);
#ifdef NDEBUG
#error Enable assertions
#endif
const Z T=Z(1)<<384;
const U N=140000000;
const Z width=2*T/N+(Z(1)<<64);
const Z four=4*T;
struct Data {
    U pairs=0,eligible=0,points=0,small=0,deep=0,closest=0;
    void print(U p,U q){
        cout<<p<<" "<<q<<" "<<pairs<<" "<<eligible<<" "<<points<<" "
            <<small<<" "<<deep<<" "<<closest<<endl;
    }
};
// Lower approximation to 2 atanh(a/b), scaled by T*2^32.
Z series(U a,U b){
    Z z=(T<<32)*a/b, sum=0;
    for(int i=1;i<301;i+=2){
        sum+=z/i;
        z=z*(a*a)/(b*b);
    }
    return 2*sum;
}
Z scaled(U p){
    static const Z ln2=series(1,3);
    U k=63-__builtin_clzl(p),h=1UL<<k;
    return (k*ln2+series(p-h,p+h)+(Z(1)<<31))>>32;
}
U power(U a,U e,U m){
    U r=1;
    while(e){if(e&1) r=r*a%m; a=a*a%m; e>>=1;}
    return r;
}
U order(U p,U q){
    U d=q-1,n=d;
    for(U t=2;t*t<=n;++t) if(n%t==0){
        while(n%t==0)n/=t;
        while(d%t==0 && power(p,d/t,q)==1)d/=t;
    }
    if(n>1 && power(p,d/n,q)==1)d/=n;
    return d;
}
struct Vec{Z a,b,z;}; // z absolute
void reduce(Vec& u, Vec& v){
    Z c=u.z/v.z;
    u.a+=c*v.a; u.b+=c*v.b; u.z-=c*v.z;
    swap(u,v);
}
// In the decreasing Euclidean remainders find a basis giving a gap certificate.
void certify(Vec u,Vec v,int cap,int gap){
    while(v.a<=(Z(1)<<cap) && v.b<=(Z(1)<<cap)){
        assert(v.z>0);
        reduce(u,v);
    }
    assert(u.z>(T>>gap)+(Z(1)<<(cap+1)));
}
void point(Data& c,U p,U q,U a,U b,const Z& z){
    ++c.points;
    assert(z>0);
    // Cheap necessary test for proximity of 4/delta to an integer.
    Z top=z>>(384-88);
    U t=top.get_ui();
    assert(t && mpz_fits_ulong_p(top.get_mpz_t()));
    if(a>=200 && b>=200 && t>=(1UL<<56)){
        U r=(W(1)<<90)%t;
        if(min(r,t-r)>(t>>18))return;
    }
    ++c.deep;
    if(a<200 || b<200){
        ++c.small;
        Z A,B; mpz_ui_pow_ui(A.get_mpz_t(),p,a); mpz_ui_pow_ui(B.get_mpz_t(),q,b);
        if(A<B)swap(A,B);
        assert(A>B && (2*(B-1)<N*(A-B) || (2*(B-1))%(A-B)!=0));
        return;
    }
    Z remainder=four%z;
    if(remainder>(z>>22) && z-remainder>(z>>22))return;
    ++c.closest;
    // 4/delta + delta/3, within 2^-60 of an integer.
    Z den=3*T*z, err=(12*T*T+z*z)%den;
    assert(err>(den>>60) && den-err>(den>>60));
}
void check(U p,U q,const Z& P,const Z& Q,Data& c){
    ++c.pairs;
    U d=order(p,q),e=order(q,p);
    if(gcd(d,e)>1)return;
    ++c.eligible;
    Vec u={d,0,d*P},v={0,e,e*Q};
    if(u.z<v.z)swap(u,v);
    certify(u,v,120,160);
    certify(u,v,60,80);
    // H < 1.44e11 * 58 * 44 * log(p) log(q) + 2.
    U A=Z(368000000000000UL*(Q+1)/T+10).get_ui();
    U B=Z(368000000000000UL*(P+1)/T+10).get_ui();
    while(v.z>width)reduce(u,v);
    if(v.a>A || v.b>B)return;
    assert(v.z>0 && v.a>0 && v.b>0);
    // j*u+k*v has signed error j*u.z-k*v.z up to reflection.
    Z J=(A*v.z+width*v.a)/(u.a*v.z+v.a*u.z);
    U jmax=J.get_ui(),a1=u.a.get_ui(),a2=v.a.get_ui(),b1=u.b.get_ui(),b2=v.b.get_ui();
    assert(J<(1UL<<31) && u.a<=v.a && u.b<=v.b);
    Z base=0;
    for(U j=0;j<=jmax;++j,base+=u.z){
        if(W(j)*a1>A || W(j)*b1>B)break;
        U hi=min((A-j*a1)/a2,(B-j*b1)/b2);
        if(!hi)break;
        Z lo=1;
        if(j)lo=(base-width+v.z-1)/v.z;
        if(lo>hi)break;
        Z err=base-lo*v.z;
        for(U k=lo.get_ui();k<=hi && err>=-width;++k,err-=v.z){
            point(c,p,q,j*a1+k*a2,j*b1+k*b2,abs(err));
        }
    }
}
int main(int argc,char** argv){
    U n=argc>1?stoul(argv[1]):1000,m=argc>2?stoul(argv[2]):1000000;
    assert(n>=3 && n<=m && m<=1000000);
    vector<bool> ok(m+1,true);
    vector<U> primes; vector<Z> logs;
    Data ordinary,even;
    cout<<"p_max q_max pairs eligible points small deep closest"<<endl;
    for(U q=2;q<=m;++q)if(ok[q]){
        for(U k=2*q;k<=m;k+=q)ok[k]=false;
        Z Q=scaled(q);
        if(q<=n){
            for(size_t i=1;i<primes.size();++i)check(primes[i],q,logs[i],Q,ordinary);
            primes.push_back(q);logs.push_back(Q);
        }
        if(q>2)check(2,q,logs[0],Q,even);
    }
    ordinary.print(n,n);even.print(2,m);
}
