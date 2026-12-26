// Second computation. g++ -O3 -std=c++17 -fopenmp audit_cube_sieve.cpp -lgmpxx -lgmp -o audit_cube_sieve
#include <gmpxx.h>
#include <vector>
#include <cassert>
#include <cstdio>
#include <cmath>
#include <algorithm>
#include <iostream>
using Z=mpz_class;
using W=unsigned long;
using H=__uint128_t;
static_assert(sizeof(W)==8);
std::vector<W> primes;
// Returns the forced divisor of a matched upper entry by direct division.
// If requested, set k to the largest integer with k^5 dividing a.
W divisor(W a,W *k=nullptr){
    if(k) *k=1;
    W value=a;
    for(W p:primes){
        if(p*p*p>a) break;
        if(a%p)continue;
        int n=0;
        while(a%p==0){++n;a/=p;}
        for(int j=0;j<3*n/5;++j) value/=p;
        if(k)for(int j=0;j<n/5;++j) *k*=p;
    }
    W h=std::sqrt((long double)a);
    while(h*h>a)--h;
    while((h+1)*(h+1)<=a)++h;
    if(h*h==a)value/=h;
    return value;
}
bool ok(Z n,Z y){
    Z m=n*n;
    if(y*y*y*y*y%m!=0)return false;
    // y < 2^169 in the ranges tested, so y|n^169 iff rad(y)|n.
    Z r;
    mpz_powm_ui(r.get_mpz_t(),n.get_mpz_t(),169,y.get_mpz_t());
    return r==0;
}
struct Record{W n=0,t=0,d=0,f=0;};
void test(W x,long s,const Z &L,Record &r){
    ++r.n;
    Z m=L/gcd(L,Z(x));
    Z y_min=Z(x)+lcm(L,Z(divisor(x)));
    Z sq=Z(x)*x,cube=sq*x;
    Z bound=cube/y_min;
    Z F=sq%m;
    if(F==0)F=m;
    for(;F<=bound;F+=m){
        ++r.t;
        if(cube%F!=0)continue;
        ++r.d;
        Z y=cube/F;
        if(ok(x,y)&&ok(x+s,y+s)&&ok(x+2*s,y+2*s)){
            #pragma omp critical
            std::cout<<"match x="<<x<<" step="<<s<<" y="<<y<<std::endl;
            ++r.f;
        }
    }
}
W power5(W k){return k*k*k*k*k;}
void audit(int a,int b,int e){
    W low=1UL<<a,high=1UL<<b;
    int length=1;
    if(e)while(power5(length+1)<=high+1)++length;
    Record totals[2];
    #pragma omp parallel
    {
        Record rec[2];
        #pragma omp for schedule(dynamic)
        for(int z=0;z<length*length;++z){
            W k=z/length+1,l=z%length+1;
            W end=high;
            if(e){
                H cutoff=1;
                for(int j=0;j<e && cutoff<high;++j)cutoff*=k*l;
                if(cutoff<end)end=W(cutoff);
                if(end<=low)continue;
            }
            // h,h+1 are the two neighbors in increasing order.
            Z A=power5(k),B=power5(l),w;
            if(B>1 && !mpz_invert(w.get_mpz_t(),A.get_mpz_t(),B.get_mpz_t()))continue;
            Z span=A*B,h=(-w*A)%span;
            Z floor_h=std::max(2UL,low-2);
            if(h<floor_h)h+=((floor_h-h+span-1)/span)*span;
            for(;h<=end;h+=span){
                W n=h.get_ui(),u,v;
                W d=divisor(n,&u);
                if(e && k!=u)continue;
                W f=divisor(n+1,&v);
                if(e && l!=v)continue;
                Z L=Z(d)*f;
                if(n-1>=low && n-1<end)test(n-1,1,L,rec[0]);
                if(n+2>=low && n+2<end)test(n+2,-1,L,rec[1]);
            }
        }
        #pragma omp critical
        for(int i=0;i<2;++i){
            totals[i].n+=rec[i].n;totals[i].t+=rec[i].t;
            totals[i].d+=rec[i].d;totals[i].f+=rec[i].f;
        }
    }
    for(int i=0;i<2;++i){
        Record r=totals[i];
        printf("lo=%d hi=%d e=%d step=%+d canonical=%lu tests=%lu divided=%lu survivors=%lu\n",
            a,b,e,1-2*i,r.n,r.t,r.d,r.f);
        fflush(stdout);
        if(r.f)std::exit(2);
    }
}
int main(){
    std::vector<bool> used(420000);
    for(W i=2;i<used.size();i++)if(!used[i]){
        primes.push_back(i);
        for(W j=2*i;j<used.size();j+=i)used[j]=true;
    }
    assert(H(used.size())*used.size()*used.size()>(1UL<<56)+1);
    audit(1,22,0);audit(22,26,12);audit(26,34,8);audit(34,56,6);
}
