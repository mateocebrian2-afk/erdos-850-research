// Independent cross-check of Stage 83. No Lean data, primitive roots,
// discrete indices or multiprecision libraries. Run with C++17 and -O3.
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using N = std::uint64_t;
struct Row { N d, r, u; };
using Rows = std::vector<Row>;

bool prime(N p) {
    for (N j=2; j*j<=p; ++j) if (p%j==0) return false;
    return p>=2;
}

// Each factor in a modular product is at most 500000.
N power(N x, N n, N p) {
    N y=1;
    for (; n; n/=2, x=x*x%p) if (n%2) y=y*x%p;
    return y;
}

void test(Rows &rows, N a, N p) {
    // Enumerate the actual image of y -> y^6, including zero.
    std::vector<bool> seen(p);
    std::vector<N> sixth(p), z, cube, right;
    for (N y=0; y<p; ++y) {
        N w=sixth[y]=power(y,6,p);
        if (!seen[w]) {
            seen[w]=true;
            z.push_back(w);
            cube.push_back(power((1+(1ULL<<a)*w)%p,3,p));
        }
    }
    right.resize(z.size());
    N last=0;
    std::size_t n=0;
    for (Row x : rows) {
        // d is positive and the rows are grouped by d.
        if (last!=x.d) {
            last=x.d;
            for (std::size_t j=0; j<z.size(); ++j) right[j]=power(z[j],x.d,p);
        }
        N f=power(3,x.u,p), g=power(2,6*x.r,p);
        for (std::size_t j=0; j<z.size(); ++j) {
            if (sixth[(f*cube[j]+p-1)%p]==g*right[j]%p) {
                rows[n++]=x;
                break;
            }
        }
    }
    rows.resize(n);
}

int main() {
    std::cout << "A,M,rows\n";
    for (N a : {1,5}) {
        Rows rows;
        for (N u=0;u<6;++u) rows.push_back({0,0,u});
        N m=6;
        for (N M : {36,180,360,2520,5040,15120,166320,332640,665280}) {
            if (M%m) throw std::logic_error("invalid modulus");
            Rows next;
            N f=M/m;
            next.reserve(rows.size()*f*f*f);
            for (N i=0;i<f;++i) for (Row x : rows) {
                N d=x.d+i*(m/6);
                if (std::gcd(d,N(6))!=1) continue;
                for (N u=x.u;u<M;u+=m) {
                    if (u%2 || u%3==0 || (M%8==0 && u%8==6)) continue;
                    for (N r=x.r;r<M/6;r+=m/6) next.push_back({d,r,u});
                }
            }
            rows.swap(next);
            for (N n=4;n<=M && n<500000 && !rows.empty();++n)
                if (M%n==0 && (m==6 || m%n!=0) && prime(n+1)) test(rows,a,n+1);
            m=M;
            std::cout << a << ',' << m << ',' << rows.size() << std::endl;
        }
        if (!rows.empty()) return 1;
    }
}
