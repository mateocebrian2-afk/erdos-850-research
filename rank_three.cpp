// Rank-three projection sieve. Standard C++17. No search limit on the starts.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using I = int64_t;
constexpr int bound = 1000000;
constexpr int periods[] = {1,2,4,12,36,72,360,720,1440,4320,21600,43200,302400};
constexpr int levels = size(periods);
vector<int> primes, auxiliary[levels];
I totals[levels], cases, assignments, unresolved;

int power(I a, int e, int p) {
    I z = 1;
    for (; e; e /= 2, a = a*a % p)
        if (e % 2) z = z*a % p;
    return int(z);
}
vector<int> factors(int n) {
    vector<int> out;
    for (int p : primes) {
        if (I(p)*p > n) break;
        if (n%p == 0) {
            out.push_back(p);
            do { n /= p; } while (n%p == 0);
        }
    }
    if (n > 1) out.push_back(n);
    return out;
}
struct Test { int p, exponent; };
struct Side {
    int multiplier;
    vector<int> bases, digits;
    vector<Test> tests[levels];
    explicit Side(int f): multiplier(f) {}
    int residue(int p) const {
        I value = multiplier;
        for (size_t i=0; i<bases.size(); ++i)
            value = value * power(bases[i],digits[i],p) % p;
        return int(value);
    }
    void prepare(int l, const vector<int>& forced) {
        int M = periods[l];
        tests[l].clear();
        for (int p : forced) {
            int o = (p-1)/gcd(p-1,M);
            for (int f : factors(o)) {
                while (o%f == 0) {
                    int e = int(I(M)*(o/f) % (p-1));
                    if (any_of(bases.begin(),bases.end(),
                               [=](int b){return power(b,e,p)!=1;})) break;
                    o /= f;
                }
            }
            tests[l].push_back({p,o});
        }
    }
    bool passes(int l) const {
        if (residue(8) != multiplier) return false;
        for (auto [p,o] : tests[l])
            if (power(residue(p),o,p) != 1) return false;
        return true;
    }
};
struct Search {
    int U, sign, last;
    bool square;
    vector<int> divisors, pool, allowed[levels];
    Side X{1}, Y{2};

    void prepare(int l) {
        vector<int> left = divisors, right = divisors;
        left.insert(left.end(),Y.bases.begin(),Y.bases.end());
        right.insert(right.end(),X.bases.begin(),X.bases.end());
        X.prepare(l,left);
        Y.prepare(l,right);
        allowed[l].clear();
        for (int p : auxiliary[l])
            if (find(left.begin(),left.end(),p)==left.end() &&
                find(right.begin(),right.end(),p)==right.end())
                allowed[l].push_back(p);
        last = l;
    }
    bool local(int l) const {
        for (int p : allowed[l]) {
            int x = X.residue(p), y = Y.residue(p);
            if (x==y) {
                if (x!=1) return false;
                continue;
            }
            I q = I(U)*(x+y-2)%p, z = (2*I(x)*y-x-y)%p;
            if (power(q,(p-1)/2,p)!=1 || power(z,(p-1)/2,p)!=1) return false;
        }
        return true;
    }
    bool lift(int l, size_t i) {
        if (l==levels) return true;
        if (l>last) prepare(l);
        size_t k = X.bases.size();
        if (i==k) {
            if (square && l==1 && all_of(X.digits.begin(),X.digits.end(),
                                        [](int e){return e==0;})) return false;
            if (!X.passes(l)) return false;
        }
        if (i==k+Y.bases.size()) {
            if (!Y.passes(l)) return false;
            ++totals[l];
            return local(l) && lift(l+1,0);
        }
        int& e = i<k ? X.digits[i] : Y.digits[i-k];
        int save = e;
        for (e=save; e<periods[l]; e+=periods[l-1])
            if (lift(l,i+1)) return true;
        e = save;
        return false;
    }
    void assign(size_t i) {
        if (i<pool.size()) {
            assign(i+1);
            for (auto s : {&X,&Y}) {
                s->bases.push_back(pool[i]);
                assign(i+1);
                s->bases.pop_back();
            }
            return;
        }
        if (X.bases.empty() || Y.bases.empty()) return;
        ++assignments;
        last=0;
        X.digits.assign(X.bases.size(),0);
        Y.digits.assign(Y.bases.size(),0);
        if (lift(1,0)) {
            ++unresolved;
            cout<<"unresolved U "<<U<<" sign "<<sign<<'\n';
        }
    }
};
int main() {
    vector<bool> sieve(bound+2,true);
    for (int p=2; p<=bound+1; ++p) if (sieve[p]) {
        primes.push_back(p);
        for (I j=I(p)*p; j<=bound+1; j+=p) sieve[j]=false;
        if (p>2) for (int l=1; l<levels; ++l)
            if (periods[l]%(p-1)==0) { auxiliary[l].push_back(p); break; }
    }
    Search s;
    int root=1;
    for (int u=9; u<=bound; u+=8) {
        s.U=u;
        s.divisors=factors(u);
        if (any_of(s.divisors.begin(),s.divisors.end(),
                   [](int p){return p%8!=1 && p%8!=3;})) continue;
        ++cases;
        while (root*root<u) ++root;
        s.square = root*root==u;
        for (int t : {-1,1}) {
            s.sign=t;
            s.pool.clear();
            for (int p : factors(u-t)) if (p%4==1) s.pool.push_back(p);
            if (s.pool.size()>=2) s.assign(0);
        }
    }
    cout<<"bound "<<bound<<" candidates "<<cases<<" assignments "<<assignments<<'\n';
    for (int l=1; l<levels; ++l)
        cout<<"period "<<periods[l]<<" before auxiliary tests "<<totals[l]<<'\n';
    cout<<"unresolved "<<unresolved<<'\n';
    return unresolved!=0;
}
