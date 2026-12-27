/*
   Independent finite height audit for Erdos #850.
   g++ -O3 -std=c++17 second.cpp -lgmpxx -lgmp -o second
   ./second 24 caps.txt

   The input is a sorted table of g, q, H. It is an external input to
   this audit. For each q dividing b it certifies M < 2^H for the row,
   with H=0 for excluded rows. No floating point arithmetic is used.
*/
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Z = mpz_class;
using U = uint64_t;
struct Counts {
    U rows=0, active=0, lower=0, kept=0, pairs=0, triples=0, small=0, matches=0;
};
static vector<int> factors(int g){
    vector<int> v;
    for(int p=2;p*p<=g;++p)if(g%p==0){
        v.push_back(p);
        do g/=p; while(g%p==0);
    }
    if(g>1)v.push_back(g);
    return v;
}
static bool is_divisor(int p,const Z& n){
    return mpz_divisible_ui_p(n.get_mpz_t(),p);
}
static bool supported(Z x,const Z& y){
    while(x!=1){
        Z v=gcd(x,y);
        if(v==1)return false;
        x/=v;
    }
    return true;
}
static Z excess(const Z& x,const Z& y){
    return y/gcd(y,x*x);
}
struct Row {
    int D,g,q,H,C;
    const Z floorM=Z(1)<<64;
    Z B,cap,minN;
    vector<int> small,base;
    Counts &cnt;
    Row(int d,int G,int Q,int h,Counts &counts):D(d),g(G),q(Q),H(h),
          C(0),B(Z(1)<<D),cap(Z(1)<<H),minN(Z(1)<<(61-D)),cnt(counts){
        for(int p:factors(g))if(p!=q)base.push_back(p);
        // min(c_i,c_j) < 2 sqrt(B)/g. Use the exact integer upper bound.
        while(U(C+1)*(C+1)*g*g < U(4)*(1ULL<<D))++C;
        assert(C>=1);
        for(int p=2;p<=C;++p){
            if(factors(p)==vector<int>{p}){
                if(g%p==0 && (p!=2 || g%4==0))continue;
                small.push_back(p);
            }
        }
    }
    // For X_h=n+d define A_d as the product of p^(v_p(X_h)-1)
    // over p <= C dividing X_h. If c_h <= C, a_h divides A_d,
    // so X_h^2 <= c_h a_h^2 Y_h <= C A_d^2 (8B(n+1)+3).
    // Only the four possible nonzero offsets d are needed.
    int test_lower(const Z& n){
        Z A[5]={1,1,1,1,1};
        bool have=false;
        for(int p:small){
            int P=p*p,r=mpz_fdiv_ui(n.get_mpz_t(),P);
            for(int d=-2;d<=2;++d)if(d && (r+d==0 || r+d==P)){
                Z x=n+d;
                assert(is_divisor(P,x));
                x/=P;
                A[2+d]*=p;
                while(is_divisor(p,x)){A[2+d]*=p; x/=p;}
                have=true;
            }
        }
        // When A=1 and n>32*B*C, the displayed inequality fails
        // since (n-2)^2 >= n^2/2 and 8B(n+1)+3 < 16Bn.
        if(!have && n>(U(32)<<D)*C)return 0;
        Z bound=C*(8*B*(n+1)+3);
        int allowed=0;
        for(int d=-2;d<=2;++d)if(d && (n+d)*(n+d)<=bound*A[d+2]*A[d+2]){
            for(int k=-1;k<=1;++k)
                if(-1<=k+d && k+d<=1)allowed|=1<<(k+1);
        }
        return allowed;
    }
    void check(const Z& n,const Z& m,int allowed){
        assert(m>n && gcd(m,n)==g && is_divisor(q,Z(m/g)));
        ++cnt.pairs;
        for(int k=-1;k<=1;++k)if(allowed & (1<<(k+1))){
            Z M=m-k,N=n-k;
            if(M<floorM || M>=cap || M>=8*B*N)continue;
            ++cnt.triples;
            int i=k==-1?0:-1, j=k==1?0:1;
            Z F=excess(N+i,M+i);
            if(F>B || F*excess(N+j,M+j)>B)continue;
            ++cnt.small;
            if(supported(N+i,M+i) && supported(M+i,N+i)
               && supported(N+j,M+j) && supported(M+j,N+j)){
                ++cnt.matches;
                cerr<<"Survivor: "<<N<<" "<<M<<" "<<k<<"\n";
            }
        }
    }
    // Every q|b row may see the same pair. This intentional redundancy
    // does not change a zero count. The other primes of b must avoid a.
    void upper(size_t h,const vector<int>& P,const Z& n,int allowed,
               const Z& lo,const Z& hi,Z m){
        if(h+1==P.size()){
            while(m<lo)m*=P[h];
            for(;m<=hi;m*=P[h])check(n,m,allowed);
            return;
        }
        for(;m<=hi;m*=P[h])upper(h+1,P,n,allowed,lo,hi,m);
    }
    void lower(size_t h,Z n){
        if(h<base.size()){
            for(;n<cap;n*=base[h])lower(h+1,n);
            return;
        }
        if(n<minN)return;
        ++cnt.lower;
        int allowed=test_lower(n);
        if(!allowed)return;
        ++cnt.kept;
        Z a=n/g;
        vector<int> P;
        for(int p:base)if(!is_divisor(p,a))P.push_back(p);
        P.push_back(q);
        Z lo=floorM-1,hi=8*B*(n+1);
        if(lo<=n)lo=n+1;
        if(hi>cap)hi=cap;
        if(lo<=hi)upper(0,P,n,allowed,lo,hi,Z(g*q));
    }
};
int main(int argc,char** argv){
    static_assert(sizeof(unsigned long)==8);
    assert(argc==3);
    int D=stoi(argv[1]);
    assert(D==24);
    ifstream in(argv[2]);
    assert(in.good());
    Counts c;
    for(int g=2;U(g)*g<(1ULL<<D);++g){
        vector<int> P=factors(g);
        if(P.size()<2)continue;
        for(int q:P){
            int G,Q,H;
            assert((in>>G>>Q>>H) && G==g && Q==q && H>=0);
            ++c.rows;
            if(H<=64)continue;
            ++c.active;
            Row(D,g,q,H,c).lower(0,g);
        }
    }
    string extra;
    assert(!(in>>extra) && in.eof());
    cout<<"D "<<D<<" rows "<<c.rows<<" active "<<c.active<<"\n"
        <<"lower entries "<<c.lower<<" kept "<<c.kept<<"\n"
        <<"candidate pairs "<<c.pairs<<" center tests "<<c.triples<<"\n"
        <<"small products "<<c.small<<" matches "<<c.matches<<"\n";
    assert(!c.matches);
}
