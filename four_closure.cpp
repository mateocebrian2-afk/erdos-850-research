// Erdős 850. The branch h > d in FOUR_CLOSURE.md. Compile with assertions.
#ifdef NDEBUG
#error Enable assertions
#endif
#include <algorithm>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;

constexpr int N = 5040, B = 1441440;
using Bits = bitset<N>;
struct Row { int d, r; Bits possible; };
struct Triple { int d, r, t; };

bool prime(int n) {
    for (int i=2; i*i<=n; ++i) if (n%i==0) return false;
    return n>=2;
}
int power(int x, int n, int l) {
    int a=1;
    for (; n; n/=2, x=x*x%l) if (n%2) a=a*x%l;
    return a;
}
int order(int l) {
    int n=1;
    for (int a=2; a!=1; a=2*a%l) ++n;
    return n;
}
int inverse(int a, int n) {
    int b=n, x=1, y=0;
    while (b) {
        int q=a/b;
        a-=q*b; swap(a,b);
        x-=q*y; swap(x,y);
    }
    assert(a==1);
    return (x%n+n)%n;
}

// Enumerate every w != 0. Normalize exponent pairs only by units modulo l-1.
// Images are identical because raising to such a power permutes the field units.
struct Place {
    int l, n, o, e;
    vector<int> index;
    unordered_map<int, Bits> cache;
    Place(int p, int sign): l(p), n(p-1), o(order(p)), e(sign), index(p,-1) {
        assert(l<4500 && o<=N);
        int a=1;
        for (int j=0; j<o; ++j) {
            index[a]=j;
            a=a*2%l;
        }
    }
    const Bits& mask(int D, int r) {
        int a=D%n, b=r%n;
        int u=a;
        while (gcd(u,n)!=1) u=(u+b)%n;
        int v=inverse(u,n);
        assert(u*v%n==1);
        a=a*v%n; b=b*v%n;
        int key=a*n+b;
        auto found=cache.find(key);
        if (found!=cache.end()) return found->second;
        Bits &allowed=cache[key];
        for (int w=1; w<l; ++w) {
            int T=4*power(w,a,l)%l, q=power(w,b,l);
            int M=(2*T+e+l)%l, V=(T+e+l)%l;
            int A=T*q%l;
            if ((1+2*A*V)%l==0 && M!=0) continue;
            if ((1+A*M)%l==0 && V!=0) continue;
            int rhs=(1+q*(M*V%l))%l;
            if (index[rhs]>=0) allowed.set(index[rhs]);
        }
        for (int k=o; k<N; k*=2) allowed |= allowed<<k;
        return allowed;
    }
};

// t = k ord_p(2). Only force factors of k visible at the current period.
bool cost(int t, int period, int D, int r, int e) {
    int lower=gcd(t,period & -period)/2;
    for (int a: {5,7,11,13}) {
        if (period%a==0 && period%(a-1)==0 && t%a==0 &&
            power(2,t,a)!=(1+(8+e)*(4+e))%a) lower*=a;
    }
    return 2*lower*r <= 2*D+r+2;
}
vector<int> places(int bound, int period) {
    vector<pair<int,int>> pairs;
    for (int l=3; l<bound; l+=2) if (prime(l)) {
        int o=order(l);
        if (period%o==0) pairs.emplace_back(o,l);
    }
    sort(pairs.begin(),pairs.end());
    vector<int> ret;
    for (auto item: pairs) ret.push_back(item.second);
    return ret;
}
vector<Triple> initial(int e) {
    vector<Row> rows;
    rows.reserve(1200000);
    Bits even;
    for (int j=0; j<N; j+=2) even.set(j);
    for (int D=1; D<3000; ++D)
        for (int r=21; 3*r<=2*D+5; r+=2)
            if (gcd(D,r)==1) rows.push_back({D,r,even});
    cout<<"sign "<<e<<" pairs "<<rows.size()<<endl;
    for (int l: places(2600,N)) {
        Place test(l,e);
        size_t used=0;
        long long count=0;
        for (auto &row: rows) {
            row.possible &= test.mask(row.d,row.r);
            if (row.possible.any()) {
                count+=row.possible.count();
                rows[used++]=row;
            }
        }
        rows.resize(used);
        cout<<"base "<<l<<" "<<used<<" "<<count<<endl;
    }
    vector<Triple> ret;
    for (auto &row: rows) for (int t=0; t<N; t+=2)
        if (row.possible[t] && cost(t,N,row.d,row.r,e))
            ret.push_back({row.d,row.r,t});
    cout<<"base cost "<<ret.size()<<endl;
    return ret;
}
void run(int e) {
    auto rows=initial(e);
    vector<Triple> lift;
    for (auto row: rows) for (int t=row.t; t<B; t+=N)
        if (cost(t,B,row.d,row.r,e)) lift.push_back({row.d,row.r,t});
    cout<<"lift with cost "<<lift.size()<<endl;
    for (int l: places(4500,B)) {
        if (N%order(l)==0 && l<2600) continue;
        Place test(l,e);
        size_t used=0;
        for (auto row: lift)
            if (test.mask(row.d,row.r)[row.t%test.o]) lift[used++]=row;
        lift.resize(used);
        cout<<"lift "<<l<<" "<<used<<endl;
        if (!used) break;
    }
    assert(lift.empty());
}
int main() {
    static_assert(B%N==0);
    for (int e: {-1,1}) run(e);
    cout<<"Both signs excluded."<<endl;
}
