// Independent numerical check of the Stage 84 projective sieve.
// g++ -std=c++17 -O3 -pthread crosscheck84.cpp -o crosscheck84
// ./crosscheck84 > crosscheck84.csv
// No input files. Prime lists and cyclic enumerations are rebuilt here.
// The Lean proofs neither import this program nor rely on its output.
#include <algorithm>
#include <array>
#include <cstdint>
#include <future>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <vector>

using i64 = std::int64_t;
constexpr std::array<int, 10> moduli =
    {36, 180, 360, 2520, 5040, 15120, 166320, 332640, 665280, 1330560};
constexpr int cutoff = 100;
constexpr int primeLimit = 500000;

int power(i64 x, int n, int p) {
    i64 result = 1;
    for (; n; n /= 2, x = x * x % p) {
        if (n % 2) result = result * x % p;
    }
    return result;
}

bool prime(int n) {
    for (int i = 2; i * i <= n; ++i) {
        if (n % i == 0) return false;
    }
    return n >= 2;
}

struct Row { int B, R, U; };

// Enumerate s = y^6 over nonzero residues, with s = h^i in the
// cyclic subgroup of sixth powers. The independent field test is
// z^(6B) = 64^R * s^D with z = 3^U * (1 + 2^A * s)^3 - 1.
// Compare the two exponents in this subgroup modulo its size w.
struct Field {
    int p, n, w;
    std::vector<int> cube, indexSix, three, index64;

    Field(int ell, int A) : p(ell), n(p - 1), w(n / std::gcd(n, 6)),
                            cube(w), indexSix(p), three(n), index64(n) {
        int h = 0;
        for (int g = 2; g < p; ++g) {
            h = power(g, 6, p);
            int order = 1;
            for (int s = h; s != 1; s = i64(s) * h % p) ++order;
            if (order == w) break;
            h = 0;
        }
        if (!h) throw std::runtime_error("Missing cyclic enumeration");
        std::vector<int> index(p, -1);
        int s = 1;
        for (int i = 0; i < w; ++i) {
            index[s] = i;
            cube[i] = power((1 + (1 << A) * s) % p, 3, p);
            s = i64(s) * h % p;
        }
        for (int z = 1; z < p; ++z) {
            indexSix[z] = index[power(z, 6, p)];
            if (indexSix[z] < 0) throw std::runtime_error("Incomplete enumeration");
        }
        int x = 1, y = 1;
        for (int i = 0; i < n; ++i) {
            three[i] = x;
            index64[i] = index[y];
            x = x * 3 % p;
            y = y * 64 % p;
        }
    }

    bool accepts(int D, Row row) const {
        const int a = three[row.U % n], r = index64[row.R % n];
        for (int i = 0; i < w; ++i) {
            if (!cube[i]) continue;
            const int z = (i64(a) * cube[i] + p - 1) % p;
            if (z && (i64(row.B) * indexSix[z] - r - i64(D) * i) % w == 0)
                return true;
        }
        return false;
    }
};

std::vector<Row> lift(const std::vector<Row>& rows, int D, int prev, int M,
                      const std::vector<Field>& fields) {
    const int L = M / 6, step = prev / 6, common = std::gcd(D, L);
    std::vector<Row> next;
    for (Row x : rows) {
        for (int B = x.B; B < L; B += step) {
            if ((B - 1) % common || std::gcd(B, L) > cutoff) continue;
            for (int U = x.U; U < M; U += prev) {
                if (U % 2 || U % 3 == 0 || (M % 8 == 0 && U % 8 == 6)) continue;
                for (int R = x.R; R < L; R += step) {
                    const Row t{B, R, U};
                    if (std::all_of(fields.begin(), fields.end(),
                            [&](const Field& f) { return f.accepts(D, t); }))
                        next.push_back(t);
                }
            }
        }
    }
    return next;
}

std::string check(int A) {
    std::ostringstream csv;
    for (int D : {1, 5, 7, 11, 35, 55, 77, 385}) {
        int prev = 6, primeCount = 0;
        std::vector<Row> rows;
        for (int U = 0; U < 6; ++U) rows.push_back({0, 0, U});
        csv << A << ',' << D;
        for (int M : moduli) {
            // Previous tests remain valid on all lifts because ell-1
            // divides prev, and both B and R enter with a factor of six.
            std::vector<Field> fields;
            for (int n = 4; n <= M && n < primeLimit; ++n) {
                if (M % n == 0 && (prev == 6 || prev % n) && prime(n + 1)) {
                    ++primeCount;
                    if (!rows.empty()) fields.emplace_back(n + 1, A);
                }
            }
            rows = lift(rows, D, prev, M, fields);
            csv << ',' << rows.size();
            prev = M;
        }
        if (primeCount != 91) throw std::runtime_error("Wrong prime count");
        const auto count = std::count_if(rows.begin(), rows.end(), [A](Row t) {
            return t.U % 8 != 4 || t.U % 32 == 4 || (A == 5 && t.U % 32 == 12);
        });
        csv << ',' << count << '\n';
        if (count != 0) throw std::runtime_error("Unexpected surviving row");
        for (Row x : rows) {
            std::cerr << "Before final filter: A=" << A << " D=" << D
                      << " B=" << x.B << " R=" << x.R << " U=" << x.U << '\n';
        }
    }
    return csv.str();
}

int main() {
    auto first = std::async(std::launch::async, check, 1);
    const auto second = check(5);
    std::cout << "A,D";
    for (int M : moduli) std::cout << ",M" << M;
    std::cout << ",after_shift_filter\n" << first.get() << second;
}
