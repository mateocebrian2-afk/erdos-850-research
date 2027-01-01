// External finite check for Stage82.screen82 from Normalized82.lean.
// c++ -std=c++17 -O3 -fopenmp period82.cpp -o period82
// OMP_NUM_THREADS=4 ./period82 >period82.log
// No input files. Omit -fopenmp to run serially.
// Add -DDIRECT to use % and the literal sixth powers throughout.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <vector>

using namespace std;
using u32 = uint32_t;
using u64 = uint64_t;
struct Row { int D, R, U; };
constexpr int limit = 500000, base = 166320, finalM = 2*base;

void require(bool ok) {
    if (!ok) {
        cerr << "Screen verification failed.\n";
        exit(1);
    }
}
bool prime(int n) {
    for (int i=2; i*i<=n; ++i) if (n%i==0) return false;
    return n>=2;
}

// For a prime p, write n=p-1 and s=gcd(6,n). A generator g enumerates
// the sixth powers of units via y=g^j for 0 <= j < n/s. Equivalence of
// two sixth powers is the same as equality of their s-th powers.
struct Field {
    int p, n, w, h;
    u64 reciprocal;
    vector<u32> pow2, pow3, powg, hth, X, Y;
    u32 rem(u64 a) const {
#if defined(DIRECT) || !defined(__SIZEOF_INT128__)
        return a%p;
#else
        // p is odd, so UINT64_MAX/p = floor(2^64/p).
        // Our inputs are below 2^64. The estimated quotient falls
        // short by at most one, so the residual is below 2*p.
        u64 q = (static_cast<__uint128_t>(a)*reciprocal)>>64;
        u64 r = a-q*p;
        return r>=u64(p) ? r-p : r;
#endif
    }
    u32 mul(u64 a, u64 b) const { return rem(a*b); }
    u32 power(u32 a, int e) const {
        u32 v=1;
        for (; e; e>>=1) {
            if (e&1) v=mul(v,a);
            a=mul(a,a);
        }
        return v;
    }
    Field(int P, int A): p(P), n(P-1), w(n/gcd(6,n)), h(gcd(6,n)),
        reciprocal(UINT64_MAX/P), pow2(n), pow3(n), powg(n), hth(p), X(w), Y(w) {
#ifdef DIRECT
        h=6;
#endif
        int g;
        for (g=2; g<p; ++g) {
            u32 v=g;
            int order=1;
            while (v!=1 && order<n) { v=mul(v,g); ++order; }
            require(v==1);
            if (order==n) break;
        }
        require(g<p);
        pow2[0]=pow3[0]=powg[0]=1;
        u32 step=power(2,h);
        for (int i=1; i<n; ++i) {
            pow2[i]=mul(pow2[i-1],step);
            pow3[i]=mul(pow3[i-1],3);
            powg[i]=mul(powg[i-1],g);
        }
        for (int i=0; i<p; ++i) hth[i]=power(i,h);
        for (int j=0; j<w; ++j)
            X[j]=power((1+mul(power(2,A),power(powg[j],6)))%p,3);
    }
    void setD(int D) {
        u32 a=powg[(h*D)%n], m=1;
        for (int j=0; j<w; ++j) { Y[j]=m; m=mul(m,a); }
    }
    bool check(int R, int U) const {
        u32 a=pow3[U%n], b=pow2[R%n];
        for (int j=0; j<w; ++j) {
            if (!X[j]) continue;
            if (hth[rem(u64(a)*X[j]+p-1)]==mul(b,Y[j])) return true;
        }
        return false;
    }
};

// Retest only fields not tested on the preceding modulus. All earlier
// tests depend only on 6D, 6R and U modulo the preceding modulus.
void filter(vector<Row>& rows, int A, int M, int old, ostream& out) {
    out << "A=" << A << " M=" << M << " start=" << rows.size() << "\n";
    for (int n=4; n<=M && n<limit && !rows.empty(); ++n) {
        if (M%n || old%n==0 || !prime(n+1)) continue;
        Field F(n+1,A);
        size_t count=0;
        int D=-1;
        for (auto x:rows) {
            if (D!=x.D) { D=x.D; F.setD(D); }
            if (F.check(x.R,x.U)) rows[count++]=x;
        }
        rows.resize(count);
        out << " " << n+1 << ":" << count;
    }
    out << "\nsurvivors=" << rows.size() << "\n";
}

// All lifts from M to factor*M. With force=true, factor is a new
// prime L and we retain exactly those lifts with L dividing U.
vector<Row> lift(const vector<Row>& rows, int M, int factor, bool force) {
    int step=M/6;
    vector<Row> next;
    next.reserve(rows.size()*factor*factor*(force?1:factor));
    if (force) require(gcd(factor,M)==1);
    for (int i=0; i<factor; ++i) for (auto x:rows) {
        if (force) {
            while (x.U%factor) x.U+=M;
            require(x.U<M*factor);
        }
        for (int j=0; j<factor; ++j) for (int k=0; k<(force?1:factor); ++k)
            next.push_back({x.D+i*step,x.R+j*step,x.U+k*M});
    }
    return next;
}

vector<Row> screen(int A, vector<Row>& prior) {
    vector<Row> rows;
    for (int D=0; D<6; ++D) if (gcd(D,6)==1)
        for (int R=0; R<6; ++R)
            for (int U=0; U<36; U+=2) if (U%3) rows.push_back({D,R,U});
    filter(rows,A,36,1,cout);
    int M=36;
    for (int newM:{180,360,2520,5040,15120,base,finalM}) {
        require(newM%M==0);
        rows=lift(rows,M,newM/M,false);
        filter(rows,A,newM,M,cout);
        M=newM;
        if (A==1 && M==base) prior=rows;
    }
    return rows;
}

#ifndef PERIOD82_LIBRARY
int main() {
    vector<Row> prior;
    require(screen(5,prior).empty());
    auto rows=screen(1,prior);
    require(!rows.empty());
    set<int> Us,Rs;
    map<int,int> gcds,counts;
    ofstream csv("period82.csv");
    csv << "A,D,R,U\n";
    for (auto x:rows) {
        require(x.U%1680==1678 && x.R%210==1 && x.U%11!=0);
        require(gcd(x.U,finalM)==2);
        csv << "1," << x.D << "," << x.R << "," << x.U << "\n";
        Us.insert(x.U);
        Rs.insert(x.R);
        ++gcds[gcd(x.U+2,finalM)];
        ++counts[x.U];
    }
    csv.close();
    require(bool(csv));
    cout << "Final projection for M=" << finalM << ": A=1 and gcd(U,M)=2\nR =";
    for (int R:Rs) cout << " " << R;
    cout << "\nU =";
    for (int U:Us) cout << " " << U;
    cout << "\nU gcd(U+2,M) count\n";
    for (int U:Us) cout << U << " " << gcd(U+2,finalM) << " " << counts[U] << "\n";
    cout << "minimum gcd(U+2,M) = " << gcds.begin()->first << "\n";
    vector<int> Ls;
    for (int L=13; L<=31; ++L) if (prime(L)) Ls.push_back(L);
    vector<string> logs(Ls.size());
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic)
#endif
    for (int i=0; i<int(Ls.size()); ++i) {
        int L=Ls[Ls.size()-1-i];
        ostringstream out;
        out << "Force " << L << " | U\n";
        auto lifts=lift(prior,base,L,true);
        filter(lifts,1,base*L,base,out);
        require(lifts.empty());
        logs[Ls.size()-1-i]=out.str();
    }
    for (auto& log:logs) cout << log;
    cout << "PASS Stage82.screen82\n";
}
#endif
