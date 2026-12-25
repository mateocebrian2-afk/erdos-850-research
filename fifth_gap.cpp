// HIGH_FIFTH.md. Exact interval search with GMP and assertions enabled.
#include <gmpxx.h>
#include <cassert>
#include <vector>
#include <iostream>
using namespace std;
using Z=mpz_class;
const Z one=1, cut=one<<16, maxE=one<<48, maxQ=one<<240;
long long countR=0, intervals=0, nearby=0, placed=0, hits=0;
Z power(const Z& t, unsigned n){
    Z u; mpz_pow_ui(u.get_mpz_t(),t.get_mpz_t(),n); return u;
}
bool support(Z x, Z y){
    Z d=gcd(x,y);
    for(Z n:{x,y}){
        while(n>1){
            Z g=gcd(n,d);
            if(g==1)return false;
            n/=g;
        }
    }
    return true;
}
void row(const Z& Q, const Z& R){
    ++countR;
    Z denom=Q-2;
    if(denom<1)denom=1;
    Z width=2*(R-1)/denom, low=R-width, high=R+width;
    if(low<16)low=16;
    auto test=[&](const Z& U){
        if(U==R) return;
        ++nearby;
        for(int j=0;j<3;j++)for(int i=0;i<3;i++)if(i!=j){
            Z num=(j-i)*(R-1), den=U-R;
            if(num%den!=0)continue;
            Z x=num/den-i;
            if(x<=0 || (x+j)%Q!=0)continue;
            ++placed;
            Z y=R*(x+j)-j;
            if(support(x,y) && support(x+1,y+1) && support(x+2,y+2)){
                ++hits;
                cout<<"match "<<x<<" "<<y<<"\n";
            }
        }
    };
    // Test all integer fourth powers and all integer powers of degrees >=21.
    unsigned bits=mpz_sizeinbase(high.get_mpz_t(),2);
    for(unsigned b=4;b<bits;b=(b==4?21:b+1)){
        ++intervals;
        Z t;
        mpz_root(t.get_mpz_t(),high.get_mpz_t(),b);
        for(;t>=2;--t){
            Z U=power(t,b);
            if(U<low)break;
            test(U);
        }
    }
}
int main(){
    vector<bool> composite(65537,false);
    row(3,81); row(5,625);
    for(int p=3;p<=65536;p+=2){
        if(composite[p])continue;
        for(int j=p+p;j<=65536;j+=p)composite[j]=true;
        for(Z E=p;E<maxE;E*=p){
            Z bound=power(E,9)<<48;
            Z small=power(E,86)<<260;
            for(Z Q=power(E,5);Q<maxQ;Q*=p){
                if(Q>(one<<32) && (E<cut ? power(Q,13)>=small : Q*Q>=bound))break;
                row(Q,E*power(Q,4));
            }
        }
    }
    cout<<"normalized rows "<<countR<<" degree tests "<<intervals<<" nearby "<<nearby<<" placements "<<placed<<" matches "<<hits<<"\n";
    // Always include every possible ratio with base 2, using its smallest
    // allowed lower valuation. The first ratio now has base 2.
    for(int a=4;a<=1010;a++)row(one<<((5*a+20)/21),one<<a);
    cout<<"cumulative rows "<<countR<<" degree tests "<<intervals<<" nearby "<<nearby<<" placements "<<placed<<" matches "<<hits<<"\n";
    assert(!hits);
}
