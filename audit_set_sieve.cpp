// Second implementation for LARGEST_CHANGES.md, adapted from audit_product_changes.cpp: one set of
// changing primes, all placements, the period extension of FOUR_CHANGES.md. The tables are joined
// through the first external prime, where the reciprocals of s-1 form a progression (0 marking s=1).
// Usage: audit_set_sieve [-P] [-m k1,k2,...] p1 p2 ... (the primes of one set); -m as in set_sieve.cpp.
#include <algorithm>
#include <sstream>
#include <string>
#include <cstdlib>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using V=vector<int>;
using I=int64_t;
const V standard={2,4,12,60,120,240,720,1440,15840};
const int depth=12;              // at most 9 standard periods and 3 extensions
V primes;
constexpr int cutoff=6*20000;
V dlog[cutoff/6+1];
int inv[1442][1442];
bool prime(int p){
    for(int q=2;q*q<=p;++q) if(p%q==0) return false;
    return p>=2;
}
void init() {
    for(int p=2;p<=cutoff/6;++p) if(prime(p)) {
        dlog[p].resize(p);
        if(p<=1441) primes.push_back(p);
        if(p<=1441) {
            inv[p][1]=1;
            for(int i=2;i<p;++i) inv[p][i]=p-(p/i)*inv[p][p%i]%p;
        }
        for(int g=1;g<p;++g) {
            int v=1,k=0;
            do {dlog[p][v]=k++; v=v*g%p;} while(v!=1);
            if(k==p-1) break;
        }
    }
}
struct Results {
    I sets=0, assignments=0, pass[depth]={}, remains=0;
};
struct Level {
    V external, linear;
};
struct Group {
    V p;
    vector<V> coeff;
    V mod, big;
    void impose(int q) {
        if(q>cutoff/6) { big.push_back(q); return; }
        V logs;
        for(int b:p) logs.push_back(dlog[q][b%q]);
        coeff.push_back(logs);
        mod.push_back(q-1);
    }
    int residue(const V& x,int q,int period=0)const{
        int r=1;
        for(size_t i=0;i<p.size();++i) {
            I u=p[i]%q;
            for(int j=period?x[i]%period:x[i];j>0;j>>=1) {
                if(j&1) r=r*u%q;
                u=u*u%q;
            }
        }
        return r;
    }
    bool check(int M,const V& x)const{
        for(size_t i=0;i<mod.size();++i)
            if(inner_product(x.begin(),x.end(),coeff[i].begin(),I(0))%gcd(M,mod[i]))return false;
        // above the tables: raise the evaluated product to (q-1)/gcd(M,q-1) and compare with 1
        for(int q:big) {
            I r=residue(x,q);
            I e=(q-1)/gcd(M,q-1), b=1;
            for(;e;e>>=1) { if(e&1) b=b*r%q; r=r*r%q; }
            if(b!=1) return false;
        }
        return true;
    }
};
struct Choice {
    V e,reciprocal,slopes;
    bool sq;
    unsigned long long bits[3]={0,0,0};   // pinned-prime power-residue bits per pure column
};
// Option -P, the pinned primes of set_sieve.cpp. A column with one changing prime p has R = p^e with
// L | e, where L is the lcm of the orders of p modulo the other odd changing primes. Then R = 1 modulo
// every prime l outside P with p^L = 1 mod l, and one of the two other ratios is 1 modulo l.
bool pinned=false;
I powmod(I b,I e,I m){ I r=1; b%=m; for(;e;e>>=1){ if(e&1) r=r*b%m; b=b*b%m; } return r; }
using Triple=array<V,3>;
struct Audit {
    V P, periods;
    V pin[3];
    // order of p modulo q: the least divisor d of q-1 with p^d = 1
    static I ord(I p,int q){ I best=q-1; for(int d=1;d*d<=q-1;++d) if((q-1)%d==0){ if(powmod(p,d,q)==1) best=min<I>(best,d); if(powmod(p,(q-1)/d,q)==1) best=min<I>(best,(q-1)/d);} return best; }
    bool pinsOk(const Choice& x,const Choice& y,const Choice& z)const{
        const Choice* c[3]={&x,&y,&z};
        for(int j=0;j<3;++j) if(!pin[j].empty()){
            unsigned long long full = pin[j].size()==64 ? ~0ULL : ((1ULL<<pin[j].size())-1);
            if((c[(j+1)%3]->bits[j] | c[(j+2)%3]->bits[j])!=full) return false;
        }
        return true;
    }
    void setPins(){
        for(int j=0;j<3;++j){
            pin[j].clear();
            if(!pinned || col[j].p.size()!=1) continue;
            int p=col[j].p[0];
            I L=1;
            for(int q:P) if(q>2 && q!=p){ I o=ord(p,q); L=L/gcd(L,o)*o; }
            for(int l=3;l<=5000 && pin[j].size()<64;++l)
                if(prime(l) && !count(P.begin(),P.end(),l) && powmod(p,L,l)==1) pin[j].push_back(l);
        }
    }
    I extended=0;
    Results total;
    Level stage[depth];
    Group col[3];
    int two;
    void enumerate(int l,int j,const V& prior,V& digits,vector<Choice>& out)const{
        if(digits.size()<prior.size()){
            int k=digits.size();
            for(int e=prior[k]; e<periods[l]; e+=l?periods[l-1]:1) {
                digits.push_back(e);
                enumerate(l,j,prior,digits,out);
                digits.pop_back();
            }
            return;
        }
        auto& g=col[j];
        if(!g.check(periods[l],digits)) return;
        if(j==1 && two>=0 && two!=1 && g.residue(digits,4)!=(two==3?3:1)) return;
        Choice a{digits,{},{},true};
        for(int e:digits) if(e&1) a.sq=false;
        for(int p:stage[l].external) a.reciprocal.push_back(inv[p][g.residue(digits,p,p-1)-1]);
        for(int pj=0;pj<3;++pj) if(pj!=j) for(size_t k=0;k<pin[pj].size();++k) {
            int q=pin[pj][k];
            I r=g.residue(digits,q,q-1);
            if(powmod(r,(q-1)/gcd(periods[l],q-1),q)==1) a.bits[pj]|=1ULL<<k;
        }
        for(int p:stage[l].linear) {
            int h=0;
            while(!count(col[h].p.begin(),col[h].p.end(),p)) ++h;
            a.slopes.push_back((p+j-h)*((g.residue(digits,p*p)-1)/p)%p);
        }
        out.push_back(move(a));
    }
    bool valid(int l,const Choice& a,const Choice& b,const Choice& c)const{
        for(size_t i=0;i<stage[l].external.size();++i) {
            int p=stage[l].external[i];
            int x=a.reciprocal[i],y=b.reciprocal[i],z=c.reciprocal[i];
            int ones=(x==0)+(y==0)+(z==0);
            if(ones==1) return false;
            if(ones==0 && (x==y || (x+z-2*y)%p)) return false;
        }
        for(size_t i=0;i<a.slopes.size();++i) {
            // The owner supplies a zero. The other two residues must coincide.
            int x=a.slopes[i], y=b.slopes[i], z=c.slopes[i];
            if((x^y^z)!=0) return false;
        }
        return true;
    }
    void descend(int l,const Triple& prev) {
        if(l==int(periods.size())){++total.remains;return;}
        vector<Choice> options[3];
        for(int j=0;j<3;++j) {
            V prefix;
            enumerate(l,j,prev[j],prefix,options[j]);
            if(options[j].empty()) return;
        }
        if(stage[l].external.empty()) {
            for(auto& x:options[0]) for(auto& y:options[1]) for(auto& z:options[2]) {
                if(x.sq+y.sq+z.sq>=2 || !valid(l,x,y,z)) continue;
                if(pinned && !pinsOk(x,y,z)) continue;
                ++total.pass[l];
                descend(l+1,{x.e,y.e,z.e});
            }
            return;
        }
        // Reciprocals of s-1 at the first external prime p form a progression, 0 marking s=1.
        // Two nonzero endpoint values x,z force y=(x+z)/2; exactly one zero forces y=0; two zeros leave y free.
        const int p=stage[l].external[0];
        vector<vector<int>> bucket(p);
        for(size_t k=0;k<options[1].size();++k) bucket[options[1][k].reciprocal[0]].push_back(int(k));
        vector<int> all(options[1].size());
        iota(all.begin(),all.end(),0);
        for(auto& x:options[0]) for(auto& z:options[2]) {
            int a=x.reciprocal[0], c=z.reciprocal[0];
            const vector<int>* cand;
            if(a && c) cand=&bucket[I(a+c)*((p+1)/2)%p];
            else if(a || c) cand=&bucket[0];
            else cand=&all;
            for(int k:*cand) {
                auto& y=options[1][k];
                if(x.sq+y.sq+z.sq>=2 || !valid(l,x,y,z)) continue;
                if(pinned && !pinsOk(x,y,z)) continue;
                ++total.pass[l];
                descend(l+1,{x.e,y.e,z.e});
            }
        }
    }
    // Same rule as four_changes.cpp: append factors l of 2,3,5,7,11,13,17,19,23 (ascending, at most
    // three) whenever some odd p in P has v_l(p-1) larger than v_l(15840).
    V chain;
    void setPeriods(){
        periods=standard;
        if(!chain.empty()) {
            periods.clear();
            I c=1;
            for(int k:chain) { c*=k; periods.push_back(int(c)); }
            return;
        }
        I cur=standard.back();
        for(int l:{2,3,5,7,11,13,17,19,23}) {
            if(periods.size()>=size_t(depth)) break;
            I big=cur;
            int v15840=0;
            for(I t=15840;t%l==0;t/=l) ++v15840;
            bool need=false;
            for(int p:P) if(p>2) {
                int v=0;
                for(int t=p-1;t%l==0;t/=l) ++v;
                need|=v>v15840;
            }
            if(need) { big*=l; periods.push_back(int(big)); cur=big; }
        }
        if(periods.size()>standard.size()) ++extended;
    }
    void process(){
        ++total.sets;
        setPeriods();
        for(int l=0;l<int(periods.size());++l) {
            stage[l].external.clear(); stage[l].linear.clear();
            for(int p:primes) if(p!=2) {
                bool owner=count(P.begin(),P.end(),p);
                int period=owner ? p*(p-1) : p-1;
                if(periods[l]%period==0 && (l==0 || periods[l-1]%period))
                    (owner?stage[l].linear:stage[l].external).push_back(p);
            }
        }
        int countLabels=P.front()==2?4:3;
        for(size_t i=1;i<P.size();++i) countLabels*=3;
        for(int code=0;code<countLabels;++code) {
            int k=code;
            for(auto& g:col) g=Group{};
            two=-1;
            for(int p:P){
                int n=p==2?4:3, j=k%n;
                k/=n;
                if(p==2) two=j;
                if(j==3) {col[0].p.push_back(2); col[2].p.push_back(2);}
                else col[j].p.push_back(p);
            }
            if(col[0].p.empty()||col[1].p.empty()||col[2].p.empty()) continue;
            ++total.assignments;
            Triple prev;
            for(int j=0;j<3;++j) {
                prev[j].resize(col[j].p.size());
                for(int p:P) if(p>2&&!count(col[j].p.begin(),col[j].p.end(),p))
                    col[j].impose(p);
            }
            setPins();
            descend(0,prev);
        }
    }
};
int main(int argc,char** argv){
    init();
    Audit a;
    for(int i=1;i<argc;++i) {
        string s=argv[i];
        if(s=="-P") { pinned=true; continue; }
        if(s=="-m" && i+1<argc) {
            stringstream c(argv[++i]);
            string k;
            while(getline(c,k,',')) a.chain.push_back(stoi(k));
        } else a.P.push_back(atoi(argv[i]));
    }
    sort(a.P.begin(),a.P.end());
    a.process();
    auto& r=a.total;
    cout<<"set"; for(int p:a.P) cout<<" "<<p;
    cout<<" periods"; for(int m:a.periods) cout<<" "<<m;
    cout<<" assignments "<<r.assignments;
    for(I x:r.pass) cout<<" "<<x;
    cout<<" unresolved "<<r.remains<<endl;
    return r.remains!=0;
}
