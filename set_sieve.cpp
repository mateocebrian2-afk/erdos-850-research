// Exact congruence sieve of CHANGING_SIEVE.md for single sets of changing primes, all placements,
// with the period extension of FOUR_CHANGES.md. Compared with product_changes.cpp, the three tables
// are joined through the first outside prime of each period: the progression identity fixes the
// centre residue from the two endpoint residues (unless both are 1), and the centre table is sorted.
// Usage: set_sieve [-P] [-m k1,k2,...] p1 p2 ... (the primes of one set). With -m the periods are the
// running products k1, k1k2, ... instead of the standard chain, and no extension is appended. Compile with C++17, no external dependencies.
#include <algorithm>
#include <string>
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
    uint64_t mask[3]={0,0,0};    // pinned-prime power-residue bits, one word per pure offset
};
// Pinned primes (option -P). If offset j carries a single changing prime p (a pure ratio p^e),
// then R_j = 1 mod q for every odd changing q outside E_j, so L = lcm ord_q(p) divides e. For every
// prime l outside S with p^L = 1 mod l, R_j = 1 mod l exactly, and the progression identity reduces
// to (R_a-1)(R_b-1) = 0 mod l for the other offsets a,b. At period M this requires s_a or s_b to be
// an M-th power residue modulo l, for every such l, whether or not l-1 divides M.
constexpr int PINMAX=5000;       // pinned primes are taken below this bound
constexpr int MAXPIN=64;         // and at most 64 of them per pure offset
bool pinned_on=false;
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
        if(j==1 && S.front()==2 && base[1].front()!=2) {
            bool both=base[0].front()==2 && base[2].front()==2;
            int v=1;
            for(size_t h=0;h<e.size();++h) if(base[1][h]%4==3 && e[h]%2) v=4-v;
            if(v!=(both?3:1)) return false;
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
                if(!possible(j,m,r.digits,r.value,l)) continue;
                for(int pj=0;pj<3;++pj) if(pj!=j) for(size_t k=0;k<pin[pj].size();++k) {
                    int q=pin[pj][k];
                    int64_t t=0;
                    for(size_t h=0;h<r.digits.size();++h) t+=int64_t(r.digits[h])*lg[q][base[j][h]%q];
                    if(t%(q-1)%gcd(m,q-1)==0) r.mask[pj]|=uint64_t(1)<<k;
                }
                table[j].push_back(move(r));
            }
            if(table[j].empty()) return false;
        }
        // Join. At the first outside prime l of this level the progression identity
        // 2uw-uv-wv-u-w+2v = 0 fixes v = (u+w-2uw)/(2-u-w) unless u=w=1 (then v is free).
        // Index the centre table by its residue at l and look up each pair of endpoint candidates.
        const auto& T1=table[1];
        if(aux[l].empty()) {
            for(const auto& a:table[0]) for(const auto& b:T1) for(const auto& c:table[2]) {
                if(a.square+b.square+c.square>1) continue;
                if(pinned_on && !pinok(a,b,c)) continue;
                if(!compatible(l,a.value,b.value,c.value)) continue;
                ++stats.lifted[l];
                if(visit(l+1,{a.digits,b.digits,c.digits})) return true;
            }
            return false;
        }
        const int64_t q=aux[l][0];
        vector<pair<int,int>> order;            // (residue at q, index in T1)
        for(size_t k=0;k<T1.size();++k) order.push_back({T1[k].value[0],int(k)});
        sort(order.begin(),order.end());
        for(const auto& a:table[0]) for(const auto& c:table[2]) {
            int64_t u=a.value[0], w=c.value[0];
            size_t lo=0, hi=order.size();
            if(!(u==1 && w==1)) {
                int64_t den=((2-u-w)%q+q)%q, num=((u+w-2*u*w)%q+q)%q;
                if(den==0) continue;            // u+w=2 with uw!=1: no centre residue works
                int v=int(num*power(den,q-2,q)%q);
                lo=lower_bound(order.begin(),order.end(),pair<int,int>{v,-1})-order.begin();
                hi=lower_bound(order.begin(),order.end(),pair<int,int>{v+1,-1})-order.begin();
            }
            for(size_t t=lo;t<hi;++t) {
                const auto& b=T1[order[t].second];
                if(a.square+b.square+c.square>1) continue;
                if(pinned_on && !pinok(a,b,c)) continue;
                if(!compatible(l,a.value,b.value,c.value)) continue;
                ++stats.lifted[l];
                if(visit(l+1,{a.digits,b.digits,c.digits})) return true;
            }
        }
        return false;
    }
    List pin[3];                 // pinned primes for each pure offset (empty if not pure)
    static int order(int64_t p,int q) {
        int k=1;
        for(int64_t v=p%q;v!=1;v=v*(p%q)%q) ++k;
        return k;
    }
    void pins() {
        for(int j=0;j<3;++j) {
            pin[j].clear();
            if(!pinned_on || base[j].size()!=1) continue;
            int p=base[j][0];
            int64_t L=1;
            for(int q:S) if(q>2 && q!=p) L=L/gcd(L,int64_t(order(p,q)))*order(p,q);
            for(int l:primes) {
                if(l<3 || l>PINMAX || int(pin[j].size())>=MAXPIN) continue;
                if(count(S.begin(),S.end(),l)) continue;
                if(power(p,int(L%(l-1)),l)==1) pin[j].push_back(l);
            }
        }
    }
    bool pinok(const Candidate& a,const Candidate& b,const Candidate& c) const {
        const Candidate* t[3]={&a,&b,&c};
        for(int j=0;j<3;++j) if(!pin[j].empty()) {
            int u=(j+1)%3, v=(j+2)%3;
            uint64_t full = pin[j].size()==64 ? ~uint64_t(0) : ((uint64_t(1)<<pin[j].size())-1);
            if((t[u]->mask[j]|t[v]->mask[j])!=full) return false;
        }
        return true;
    }
    void assign(size_t i) {
        if(i<S.size()) {
            for(int t=0;t<(S[i]==2?4:3);++t) {
                for(int j=0;j<3;++j) if(t==j||(t==3 && j!=1)) base[j].push_back(S[i]);
                assign(i+1);
                for(int j=0;j<3;++j) if(t==j||(t==3 && j!=1)) base[j].pop_back();
            }
            return;
        }
        for(int j=0;j<3;++j) if(base[j].empty()) return;
        State initial;
        for(int j=0;j<3;++j) initial[j].resize(base[j].size());
        pins();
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
    List chain;                  // optional multipliers replacing the standard chain
    void periods() {
        M=standard;
        if(!chain.empty()) { M.clear(); int64_t c=1; for(int k:chain) { c*=k; M.push_back(int(c)); } }
        const int base[]={2,3,5,7,11,13,17,19,23}, have[]={5,2,1,0,1,0,0,0,0};
        int64_t cur=M.back();
        for(int k=0;k<9 && chain.empty() && M.size()<size_t(MAXLEVELS);++k) {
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
    void run(const List& set) {
        {
            ++stats.sets;
            S=set;
            periods();
            if(M.size()>standard.size()) ++stats.extended;
            base={List{},List{},List{}};
            assign(0);
        }
    }
};
int main(int argc,char** argv) {
    List set, chain;
    for(int i=1;i<argc;++i) {
        string a=argv[i];
        if(a=="-P") { pinned_on=true; continue; }
        if(a=="-m" && i+1<argc) {
            string c=argv[++i];
            for(size_t pos=0;pos<c.size();) {
                size_t e=c.find(',',pos);
                if(e==string::npos) e=c.size();
                chain.push_back(stoi(c.substr(pos,e-pos)));
                pos=e+1;
            }
        } else set.push_back(atoi(argv[i]));
    }
    sort(set.begin(),set.end());
    const int top=max({set.back(),AUX,PINMAX});
    lg.resize(top+1); pw.resize(top+1);
    vector<bool> ok(top+1,true);
    for(int p=2;p<=top;++p) if(ok[p]) {
        primes.push_back(p);
        for(int i=p+p;i<=top;i+=p) ok[i]=false;
        if(p>2) tables(p);
    }
    Sieve v;
    v.chain=chain;
    v.run(set);
    const auto& c=v.stats;
    cout<<"set"; for(int p:set) cout<<" "<<p;
    cout<<" periods"; for(int m:v.M) cout<<" "<<m;
    cout<<" assignments "<<c.assignments;
    for(auto n:c.lifted) cout<<" "<<n;
    cout<<" unresolved "<<c.survivors<<endl;
    return c.survivors!=0;
}
