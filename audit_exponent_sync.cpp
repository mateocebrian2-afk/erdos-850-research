// Verify the lifting certificate independently, starting at modulus 60060.
// Compile with g++ -std=c++17 -O3 audit_exponent_sync.cpp -o audit_sync
// Run ./audit_sync < exponent_sync.log
#include <algorithm>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Enable assertions
#endif
using namespace std;

using Row = vector<int>;
const int maxq = 4000000;
const int limit = 10000;
const pair<int,int> cases[] = {
    {20002925,5}, {20012283,3}, {20018408,8}, {20020608,48},
    {20045767,7}, {20047111,7}, {20049134,14}, {20061848,8},
    {20067607,7}, {20070968,8}, {20076248,8}, {20083928,8},
    {20084406,6}, {20095831,7}, {20097027,27}, {21821191,7}
};

int power(long long a, int n, int q) {
    long long z = 1;
    while (n) {
        if (n%2) z = z*a%q;
        n /= 2;
        a = a*a%q;
    }
    return int(z);
}

map<int,int> factor(int n) {
    map<int,int> f;
    for (int p=2; p*p<=n; ++p)
        while (n%p==0) { ++f[p]; n/=p; }
    if (n>1) ++f[n];
    return f;
}

// Column elimination on the transpose. All exponent moduli here are prime.
bool independent(vector<Row> a, int r) {
    int k=0;
    for (int j=0; j<int(a[0].size()) && k<int(a.size()); ++j) {
        int i=k;
        while (i<int(a.size()) && !a[i][j]) ++i;
        if (i==int(a.size())) continue;
        swap(a[k],a[i]);
        for (i=k+1; i<int(a.size()); ++i) {
            int v=a[i][j];
            for (int c=j; c<int(a[i].size()); ++c)
                a[i][c]=((a[i][c]*a[k][j]-v*a[k][c])%r+r)%r;
        }
        ++k;
    }
    return k==int(a.size());
}

int main() {
    vector<bool> prime(maxq+1,true);
    prime[0]=prime[1]=false;
    for (int i=2; i*i<=maxq; ++i) if (prime[i])
        for (int j=i*i; j<=maxq; j+=i) prime[j]=false;
    vector<Row> supports;
    set<int> starts;
    for (auto [x,t]:cases) {
        starts.insert(t);
        for (int i=0; i<3; ++i) {
            Row s;
            for (auto [p,e]:factor(x+i)) s.push_back(p);
            for (auto [p,e]:factor(t+i)) assert((x+i)%p==0);
            supports.push_back(s);
        }
    }
    map<int,int> known = factor(60060);
    vector<int> index(maxq+1,-1), touched;
    vector<unsigned char> mark(maxq+1);
    set<int> used;
    string line;
    int stages=0;
    long long checks=0;
    while (getline(cin,line) && line.find("Stages")!=0) {
        istringstream input(line);
        int v=0,r=0,q;
        input>>v>>r;
        assert(2<=r && r<=limit && prime[r] && v>=r && v<=2*limit);
        auto fv=factor(v);
        assert(fv.size()==1 && fv.at(r)==known[r]+1);
        vector<vector<Row>> systems;
        for (const Row &s:supports) systems.emplace_back(s.size());
        while (input>>q) {
            assert(q>2 && q<=maxq && prime[q] && used.insert(q).second);
            assert((q-1)%v==0 && ((q-1)/v)%r!=0);
            for (auto [p,e]:factor((q-1)/v)) assert(known[p]>=e);
            // Use a different ordering of the same roots.
            int b=1;
            for (int g=q-1; b==1 && g>0; --g) b=power(g,(q-1)/r,q);
            assert(b!=1 && power(b,r,q)==1);
            long long z=1;
            for (int e=0; e<r; ++e) {
                assert(index[z]<0);
                index[z]=e;
                touched.push_back(int(z));
                z=z*b%q;
            }
            map<int,bool> unique;
            for (int t:starts) {
                if (t%q==0 || (t+1)%q==0 || (t+2)%q==0) continue;
                // Direct intersection of three translated sets of residues.
                for (int a:touched) mark[(a*t)%q]=1;
                for (int a:touched) mark[(a*(t+1)+q-1)%q]|=2;
                int count=0;
                for (int a:touched) count+=mark[(a*(t+2)+q-2)%q]==3;
                for (int a:touched) {
                    mark[(a*t)%q]=0;
                    mark[(a*(t+1)+q-1)%q]=0;
                }
                assert(count>=1);
                unique[t]=count==1;
                checks+=r;
            }
            int k=0;
            for (auto [x,t]:cases) {
                if (x%q && (x+1)%q && (x+2)%q && unique[t]) {
                    for (int i=k; i<k+3; ++i) {
                        int j=0;
                        for (int p:supports[i]) {
                            int d=(r==2 && p==2)?4:r;
                            int c=index[power(p,(q-1)/d,q)];
                            assert(c>=0);
                            systems[i][j++].push_back(c);
                        }
                    }
                }
                k+=3;
            }
            for (int a:touched) index[a]=-1;
            touched.clear();
        }
        for (const auto &s:systems) assert(independent(s,r));
        ++known[r];
        ++stages;
    }
    // Base 2 is guaranteed one fewer factor of 2 than the odd bases.
    --known[2];
    for (int k=1; k<=limit; ++k)
        for (auto [p,e]:factor(k)) assert(known[p]>=e);
    assert(stages==1274 && used.size()==10016);
    cout<<stages<<" stages, "<<used.size()<<" primes, "<<checks
        <<" translated triples. All 48 systems have full rank at every step.\n";
}
