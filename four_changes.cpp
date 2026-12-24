// Four changing primes, the prime 2 changing at both endpoints.
// Exact congruence sieve of CHANGING_SIEVE.md restricted to S={2,q,r,s} with odd q<r<s<=B.
// Residues modulo odd primes are evaluated through a table of discrete logarithms.
// Usage: four_changes B [shard nshards [q r s]]; q<r<s selects a single set for checks. Compile with C++17, no external dependencies.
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
List primes;
vector<List> lg, pw;             // lg[p][a] = discrete log of a, pw[p][k] = g^k, for primes p

int power(int64_t a,int e,int64_t m) {
    int64_t b=1;
    a%=m;
    while(e) {
        if(e%2) b=b*a%m;
        a=a*a%m;
        e/=2;
    }
    return int(b);
}
void tables(int p) {
    lg[p].assign(p,-1);
    pw[p].assign(p-1,0);
    for(int g=2;;++g) {
        int64_t v=1;
        int k=0;
        do { pw[p][k]=int(v); lg[p][v]=k; v=v*g%p; ++k; } while(v!=1);
        if(k==p-1) return;
    }
}

struct Counts {
    int64_t sets=0, assignments=0, survivors=0;
    int64_t lifted[MAXLEVELS]={};
    int64_t extended=0;
};
struct Candidate {
    List digits, value;
    bool square;
};
struct Sieve {
    Counts stats;
    List S;
    State base;
    List M;                      // periods for the current set
    List aux[MAXLEVELS], shared[MAXLEVELS];
    int64_t counter=0;
    int shard=0, nshards=1;
    List only;                   // optional single set {2,q,r,s} for checks

    // log of the product of base^e modulo an odd prime p outside the bases
    int64_t logvalue(int j,const List& e,int p) const {
        int64_t t=0;
        for(size_t h=0;h<e.size();++h) t+=int64_t(e[h])*lg[p][base[j][h]%p];
        return t%(p-1);
    }
    bool possible(int j, int m, const List& e, List& values, int l) const {
        for(int p:S) {
            if(p==2 || count(base[j].begin(),base[j].end(),p)) continue;
            // the product must be an m-th power residue modulo p: log divisible by gcd(m,p-1)
            if(logvalue(j,e,p)%gcd(m,p-1)) return false;
        }
        if(j==1) {
            // 2 changes at both endpoints, so the centre is odd and D = 2 mod 4: R_1 = 3 mod 4
            int v=1;
            for(size_t h=0;h<e.size();++h) if(base[1][h]%4==3 && e[h]%2) v=4-v;
            if(v!=3) return false;
        }
        for(int p:aux[l]) values.push_back(pw[p][logvalue(j,e,p)]);
        for(int p:shared[l]) {
            bool own=count(base[j].begin(),base[j].end(),p);
            int64_t v=1;
            if(!own) for(size_t h=0;h<e.size();++h) v=v*power(base[j][h],e[h],int64_t(p)*p)%(int64_t(p)*p);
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
            ++stats.lifted[l];
            if(visit(l+1,{a.digits,b.digits,c.digits})) return true;
        }
        return false;
    }
    void assign(size_t i) {
        if(i<S.size()) {
            for(int t=0;t<3;++t) {
                base[t].push_back(S[i]);
                assign(i+1);
                base[t].pop_back();
            }
            return;
        }
        if(base[1].empty()) return;   // the centre needs a changing prime
        State initial;
        for(int j=0;j<3;++j) initial[j].resize(base[j].size());
        ++stats.assignments;
        if(visit(0,initial)) {
            ++stats.survivors;
            cout<<"unresolved";
            for(const auto& g:base) {cout<<" |"; for(int p:g) cout<<" "<<p;}
            cout<<endl;
        }
    }
    // Periods for a set: the standard list, then up to three factors l (ascending) taken from
    // 2,3,5,7,11,13,17,19,23 whenever some p-1 (p in S odd) has more factors l than 15840 does.
    void periods() {
        M=standard;
        const int base[]={2,3,5,7,11,13,17,19,23}, have[]={5,2,1,0,1,0,0,0,0};
        int64_t cur=standard.back();
        for(int k=0;k<9 && M.size()<size_t(MAXLEVELS);++k) {
            bool need=false;
            for(int p:S) if(p>2) {
                int v=0, t=p-1;
                while(t%base[k]==0) {t/=base[k]; ++v;}
                if(v>have[k]) need=true;
            }
            if(need) { cur*=base[k]; M.push_back(int(cur)); }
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
    void run(int B) {
        List odd;
        for(int p:primes) if(p>2 && p<=B) odd.push_back(p);
        for(size_t a=0;a<odd.size();++a) for(size_t b=a+1;b<odd.size();++b) for(size_t c=b+1;c<odd.size();++c) {
            if((counter++)%nshards!=shard) continue;
            if(!only.empty() && List{odd[a],odd[b],odd[c]}!=only) continue;
            ++stats.sets;
            S={2,odd[a],odd[b],odd[c]};
            periods();
            if(M.size()>standard.size()) ++stats.extended;
            // 2 at both endpoints; the odd primes are placed by assign
            base={List{2},List{},List{2}};
            S.erase(S.begin());
            assign(0);
            S.insert(S.begin(),2);
        }
    }
};
int main(int argc,char** argv) {
    if(argc<2) return 2;
    const int B=atoi(argv[1]), shard=argc>2?atoi(argv[2]):0, nshards=argc>3?atoi(argv[3]):1;
    const int top=max(B,AUX);
    lg.resize(top+1); pw.resize(top+1);
    vector<bool> ok(top+1,true);
    for(int p=2;p<=top;++p) if(ok[p]) {
        primes.push_back(p);
        for(int i=p+p;i<=top;i+=p) ok[i]=false;
        if(p>2) tables(p);
    }
    Sieve v; v.shard=shard; v.nshards=nshards;
    if(argc>6) v.only={atoi(argv[4]),atoi(argv[5]),atoi(argv[6])};
    v.run(B);
    const auto& c=v.stats;
    cout<<"B "<<B<<" shard "<<shard<<"/"<<nshards<<" sets "<<c.sets<<" with_extension "<<c.extended<<" assignments "<<c.assignments;
    for(auto n:c.lifted) cout<<" "<<n;
    cout<<" unresolved "<<c.survivors<<endl;
    return c.survivors!=0;
}
