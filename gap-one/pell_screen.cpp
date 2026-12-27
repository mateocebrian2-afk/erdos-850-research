// g++ -O3 -std=c++17 pell_screen.cpp -lgmpxx -lgmp -o pell_screen
#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#include <limits>
#include <stdexcept>
using namespace std;
using Z=mpz_class;
using U=uint64_t;
static_assert(sizeof(unsigned long)>=8);
constexpr unsigned mod=1000000007;
struct Record { U key; Z center; };
vector<Record> records;
vector<pair<unsigned long,vector<unsigned>>> blocks;
U least_all,least_odd,terms,above,total,sumN,maxbits,pell;
void require(bool ok) {
    if (!ok) throw runtime_error("arithmetic check failed");
}
void make_blocks(unsigned bound) {
    vector<bool> sieve(bound+1,true);
    unsigned long mult=1;
    vector<unsigned> ps;
    for (unsigned p=2;p<=bound;p++) if (sieve[p]) {
        for (unsigned i=p*p;i<=bound;i+=p) sieve[i]=false;
        if (mult>numeric_limits<unsigned long>::max()/p) {
            blocks.emplace_back(mult,ps);
            mult=1; ps.clear();
        }
        mult*=p; ps.push_back(p);
    }
    if (!ps.empty()) blocks.emplace_back(mult,ps);
}
// Any matches give identical divisibility data. Hash collisions add comparisons.
void add(const Z& n) {
    if (n<3) return;
    U key=0;
    for (const auto& entry:blocks) {
        auto z=mpz_fdiv_ui(n.get_mpz_t(),entry.first);
        for (unsigned p:entry.second) {
            unsigned r=z%p;
            if (r==0 || r==1 || r==p-1)
                key=key*UINT64_C(1000000007)+4*p+(r==0?0:(r==1?1:2));
        }
    }
    records.push_back({key,n});
    total++;
    sumN=(sumN+mpz_fdiv_ui(n.get_mpz_t(),mod))%mod;
}
void visit(unsigned d,unsigned root,unsigned bits) {
    // At convergent u/v, u^2-dv^2 is the signed next complete denominator.
    unsigned m=0,den=1,a=root;
    bool positive=false;
    Z prev=0,u=1,oldv=1,v=0;
    for (;;) {
        prev+=a*u; swap(prev,u);
        oldv+=a*v; swap(oldv,v);
        m=a*den-m;
        require(m*m<d && (d-m*m)%den==0);
        den=(d-m*m)/den;
        if (positive && den==1) break;
        a=(root+m)/den;
        positive=!positive;
    }
    require(u*u-d*v*v==1 && v>0);
    least_all++;
    if (mpz_odd_p(u.get_mpz_t())) least_odd++;
    const Z twice=2*u;
    Z before=1;
    for (unsigned r=1;;r++) {
        U b=mpz_sizeinbase(u.get_mpz_t(),2);
        if (b>bits && r>1) break;
        pell++; add(u); // endpoint pair
        if (mpz_odd_p(u.get_mpz_t())) {
            terms++; above+=(b>bits);
            maxbits=max(maxbits,b);
            Z t=(u-1)/2;
            add(t); add(t+1);
        }
        if (b>bits) break;
        Z next=twice*u-before;
        require(next>u);
        swap(before,u); swap(next,u);
    }
}
bool same(Z a,Z b) {
    Z g;
    mpz_gcd(g.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());
    if (g==1) return false; // all tested entries >= 2
    mpz_divexact(a.get_mpz_t(),a.get_mpz_t(),g.get_mpz_t());
    mpz_divexact(b.get_mpz_t(),b.get_mpz_t(),g.get_mpz_t());
    for (Z* z:{&a,&b}) {
        Z f=g;
        while (*z>1) {
            mpz_gcd(f.get_mpz_t(),f.get_mpz_t(),z->get_mpz_t());
            if (f==1) return false;
            mpz_divexact(z->get_mpz_t(),z->get_mpz_t(),f.get_mpz_t());
        }
    }
    return true;
}
int main(int argc,char** argv) {
    unsigned bound=argc>1?stoul(argv[1]):1048576;
    unsigned bits=argc>2?stoul(argv[2]):257;
    unsigned pmax=argc>3?stoul(argv[3]):509;
    require(bound>=2 && bound<=100000000 && pmax>=3 && pmax<50000 && bits<=4096);
    cout<<"d <= "<<bound<<" | u < 2^"<<bits<<" or least | prime filter <= "<<pmax<<endl;
    make_blocks(pmax);
    vector<bool> ok(bound+1,true);
    for (unsigned i=2;i*i<=bound;i++)
        for (unsigned j=i*i;j<=bound;j+=i*i) ok[j]=false;
    unsigned root=1;
    for (unsigned i=2;i<=bound;i++) {
        if ((root+1)*(root+1)<=i) root++;
        if (ok[i]) visit(i,root,bits);
    }
    cout<<"squarefree d "<<least_all<<" | odd least "<<least_odd<<" | odd terms "<<terms
        <<" | above bit range "<<above<<" | largest odd bit length "<<maxbits<<endl;
    cout<<"Pell terms "<<pell<<" | center records "<<total<<" | sum mod "<<mod<<" = "<<sumN<<endl;
    auto less_record=[](const Record& a,const Record& b){
        return a.key==b.key ? a.center<b.center : a.key<b.key;
    };
    sort(records.begin(),records.end(),less_record);
    records.erase(unique(records.begin(),records.end(),[](const Record&a,const Record&b){
        return a.center==b.center;
    }),records.end());
    U tested=0,middle=0,left=0,hits=0,largest=0;
    for (size_t i=0,j;i<records.size();i=j) {
        j=i+1;
        while (j<records.size() && records[j].key==records[i].key) j++;
        largest=max<U>(largest,j-i);
        for (size_t s=i;s<j;s++) for (size_t t=i;t<s;t++) {
            const Z& a=records[t].center;
            const Z& b=records[s].center;
            tested++;
            if (!same(a,b)) continue;
            middle++;
            if (!same(a-1,b-1)) continue;
            left++;
            cout<<"first two supports agree "<<a<<" "<<b<<endl;
            if (same(a+1,b+1)) {
                hits++;
                cout<<"MATCH "<<a<<" "<<b<<endl;
            }
        }
    }
    cout<<"distinct centers "<<records.size()<<" | largest bucket "<<largest
        <<" | candidates "<<tested<<" | middle "<<middle<<" | middle and left "<<left
        <<" | matches "<<hits<<endl;
    return hits!=0;
}
