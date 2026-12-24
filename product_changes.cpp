// Product of the changing primes: every squarefree P <= N with at least three prime factors.
// Exact congruence sieve of CHANGING_SIEVE.md with all placements, the period extension of
// FOUR_CHANGES.md, and discrete logarithms: tables for primes up to 20000, baby-step giant-step above.
// Usage: product_changes N [shard nshards]. Compile with C++17, no external dependencies.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using List = vector<int>;
using State = array<List,3>;
const List standard = {2,4,12,60,120,240,720,1440,15840};
constexpr int MAXLEVELS=12;      // 9 standard periods and at most 3 extensions
constexpr int AUX=1441;          // auxiliary primes are taken up to 1441 at every level
constexpr int TABLE=20000;       // discrete-log tables up to this bound
List primes;                     // primes up to TABLE
vector<List> lg, pw;             // lg[p][a] = log of a, pw[p][k] = g^k (pw only up to AUX)

int64_t power(int64_t a,int64_t e,int64_t m) {
    int64_t b=1;
    a%=m;
    while(e) {
        if(e%2) b=b*a%m;
        a=a*a%m;
        e/=2;
    }
    return b;
}
int primitive_root(int p) {
    List f;
    int t=p-1;
    for(int d=2;d*d<=t;++d) if(t%d==0) { f.push_back(d); while(t%d==0) t/=d; }
    if(t>1) f.push_back(t);
    for(int g=2;;++g) {
        bool ok=true;
        for(int q:f) if(power(g,(p-1)/q,p)==1) { ok=false; break; }
        if(ok) return g;
    }
}
// discrete log of a to base g modulo p by baby-step giant-step
int dlog(int a,int g,int p) {
    int m=1;
    while(int64_t(m)*m<p) ++m;
    vector<pair<int,int>> baby;
    int64_t v=1;
    for(int j=0;j<m;++j) { baby.push_back({int(v),j}); v=v*g%p; }
    sort(baby.begin(),baby.end());
    int64_t step=power(power(g,m,p),p-2,p), cur=a%p;
    for(int i=0;i<=m;++i) {
        auto it=lower_bound(baby.begin(),baby.end(),pair<int,int>{int(cur),-1});
        if(it!=baby.end() && it->first==cur) return int((int64_t(i)*m+it->second)%(p-1));
        cur=cur*step%p;
    }
    abort();
}
void tables(int p) {
    lg[p].assign(p,-1);
    List w(p-1);
    for(int g=2;;++g) {
        int64_t v=1;
        int k=0;
        do { w[k]=int(v); lg[p][v]=k; v=v*g%p; ++k; } while(v!=1);
        if(k==p-1) break;
    }
    if(p<=AUX) pw[p]=w;
}

struct Counts {
    int64_t sets=0, assignments=0, survivors=0, extended=0;
    int64_t lifted[MAXLEVELS]={};
};
struct Candidate {
    List digits, value;
    bool square;
};
struct Sieve {
    Counts stats[8];
    int f=0;                     // size of the current set
    List S, M;
    State base, bidx;            // primes at each offset and their indices in S
    vector<List> L;              // L[i][k] = log of S[k] modulo S[i], for odd S[i]
    List aux[MAXLEVELS], shared[MAXLEVELS];

    bool possible(int j, int m, const List& e, List& values, int l) const {
        for(size_t i=0;i<S.size();++i) {
            int p=S[i];
            if(p==2 || count(base[j].begin(),base[j].end(),p)) continue;
            int64_t t=0;
            for(size_t h=0;h<e.size();++h) t+=int64_t(e[h])*L[i][bidx[j][h]];
            // an m-th power residue modulo p: log divisible by gcd(m,p-1)
            if(t%gcd(m,p-1)) return false;
        }
        if(j==1 && S.front()==2 && base[1].front()!=2) {
            bool both=base[0].front()==2 && base[2].front()==2;
            int v=1;
            for(size_t h=0;h<e.size();++h) if(base[1][h]%4==3 && e[h]%2) v=4-v;
            if(v!=(both?3:1)) return false;
        }
        for(int p:aux[l]) {
            int64_t t=0;
            for(size_t h=0;h<e.size();++h) t+=int64_t(e[h])*lg[p][base[j][h]%p];
            values.push_back(pw[p][t%(p-1)]);
        }
        for(int p:shared[l]) {
            bool own=count(base[j].begin(),base[j].end(),p);
            int64_t v=1, q=int64_t(p)*p;
            if(!own) for(size_t h=0;h<e.size();++h) v=v*power(base[j][h],e[h],q)%q;
            values.push_back(own ? 0 : int(v));
        }
        return true;
    }
    bool compatible(int l,const List& a,const List& b,const List& c) const {
        size_t i=0;
        for(int p:aux[l]) {
            int64_t u=a[i],v=b[i],w=c[i];
            ++i;
            if((u==v && u!=1)||(u==w && u!=1)||(v==w && v!=1)) return false;
            if((2*u*w-u*v-w*v-u-w+2*v)%p) return false;
        }
        for(int p:shared[l]) {
            int u=a[i],v=b[i],w=c[i];
            ++i;
            // 0 marks the unique owner of p
            int error = !u ? v-1-2*(w-1) : (!v ? u+w-2 : 2*(u-1)-(v-1));
            if(error%(p*p)) return false;
        }
        return true;
    }
    bool visit(int l,const State& previous) {
        if(l==int(M.size())) return true;
        int m=M[l],step=l?M[l-1]:1;
        array<vector<Candidate>,3> table;
        for(int j=0;j<3;++j) {
            int choices=1;
            for(size_t h=0;h<base[j].size();++h) choices*=m/step;
            for(int code=0;code<choices;++code) {
                Candidate r{previous[j],{},true};
                int k=code;
                for(int& e:r.digits) {
                    e+=step*(k%(m/step));
                    k/=m/step;
                    if(e%2) r.square=false;
                }
                if(possible(j,m,r.digits,r.value,l)) table[j].push_back(move(r));
            }
            if(table[j].empty()) return false;
        }
        for(const auto& a:table[0]) for(const auto& b:table[1]) for(const auto& c:table[2]) {
            if(a.square+b.square+c.square>1) continue;
            if(!compatible(l,a.value,b.value,c.value)) continue;
            ++stats[f].lifted[l];
            if(visit(l+1,{a.digits,b.digits,c.digits})) return true;
        }
        return false;
    }
    void assign(size_t i) {
        if(i<S.size()) {
            // an odd prime at one offset; 2 at one offset or at both endpoints
            for(int t=0;t<(S[i]==2?4:3);++t) {
                for(int j=0;j<3;++j) if(t==j||(t==3 && j!=1)) { base[j].push_back(S[i]); bidx[j].push_back(int(i)); }
                assign(i+1);
                for(int j=0;j<3;++j) if(t==j||(t==3 && j!=1)) { base[j].pop_back(); bidx[j].pop_back(); }
            }
            return;
        }
        State initial;
        for(int j=0;j<3;++j) {
            if(base[j].empty()) return;
            initial[j].resize(base[j].size());
        }
        ++stats[f].assignments;
        if(visit(0,initial)) {
            ++stats[f].survivors;
            cout<<"unresolved";
            for(const auto& g:base) {cout<<" |"; for(int p:g) cout<<" "<<p;}
            cout<<endl;
        }
    }
    // Same rule as FOUR_CHANGES.md: append factors l of 2,3,5,7,11,13,17,19,23 (ascending, at most
    // three) whenever some odd p in S has v_l(p-1) larger than v_l(15840).
    void periods() {
        M=standard;
        const int fac[]={2,3,5,7,11,13,17,19,23}, have[]={5,2,1,0,1,0,0,0,0};
        int64_t cur=standard.back();
        for(int k=0;k<9 && M.size()<size_t(MAXLEVELS);++k) {
            bool need=false;
            for(int p:S) if(p>2) {
                int v=0, t=p-1;
                while(t%fac[k]==0) {t/=fac[k]; ++v;}
                if(v>have[k]) need=true;
            }
            if(need) { cur*=fac[k]; M.push_back(int(cur)); }
        }
        for(size_t l=0;l<M.size();l++) {
            aux[l].clear();
            shared[l].clear();
            for(int p:primes) if(p>2 && p<=AUX && !count(S.begin(),S.end(),p) &&
                                 M[l]%(p-1)==0 && (l==0 || M[l-1]%(p-1))) aux[l].push_back(p);
            for(int p:S) if(p>2 && M[l]%(int64_t(p)*(p-1))==0 &&
                           (l==0 || M[l-1]%(int64_t(p)*(p-1)))) shared[l].push_back(p);
        }
    }
    void run(const List& set) {
        S=set;
        f=int(S.size());
        ++stats[f].sets;
        L.assign(S.size(),List(S.size(),0));
        for(size_t i=0;i<S.size();++i) if(S[i]>2) {
            int p=S[i], g=p>TABLE ? primitive_root(p) : 0;
            for(size_t k=0;k<S.size();++k) if(k!=i)
                L[i][k]= p<=TABLE ? lg[p][S[k]%p] : dlog(S[k],g,p);
        }
        periods();
        if(M.size()>standard.size()) ++stats[f].extended;
        for(auto& b:base) b.clear();
        for(auto& b:bidx) b.clear();
        assign(0);
    }
};
int main(int argc,char** argv) {
    if(argc<2) return 2;
    const int N=atoi(argv[1]), shard=argc>2?atoi(argv[2]):0, nshards=argc>3?atoi(argv[3]):1;
    lg.resize(TABLE+1); pw.resize(AUX+1);
    vector<bool> ok(TABLE+1,true);
    for(int p=2;p<=TABLE;++p) if(ok[p]) {
        primes.push_back(p);
        for(int i=p+p;i<=TABLE;i+=p) ok[i]=false;
        if(p>2) tables(p);
    }
    // smallest prime factors up to N
    List spf(N+1,0);
    for(int i=2;i<=N;++i) if(!spf[i]) for(int64_t k=i;k<=N;k+=i) if(!spf[k]) spf[k]=i;
    Sieve v;
    int64_t counter=0;
    for(int n=30;n<=N;++n) {
        List set;
        int t=n;
        bool squarefree=true;
        while(t>1) {
            int p=spf[t];
            t/=p;
            if(t%p==0) { squarefree=false; break; }
            set.push_back(p);
        }
        if(!squarefree || set.size()<3) continue;
        if((counter++)%nshards!=shard) continue;
        v.run(set);
    }
    cout<<"N "<<N<<" shard "<<shard<<"/"<<nshards<<endl;
    cout<<"size sets with_extension assignments";
    for(size_t l=0;l<size_t(MAXLEVELS);++l) cout<<(l<standard.size() ? " M"+to_string(standard[l]) : " E"+to_string(l-standard.size()+1));
    cout<<" unresolved"<<endl;
    int64_t left=0;
    for(int k=3;k<8;++k) {
        const auto& c=v.stats[k];
        if(!c.sets) continue;
        cout<<k<<" "<<c.sets<<" "<<c.extended<<" "<<c.assignments;
        for(auto n:c.lifted) cout<<" "<<n;
        cout<<" "<<c.survivors<<endl;
        left+=c.survivors;
    }
    return left!=0;
}
