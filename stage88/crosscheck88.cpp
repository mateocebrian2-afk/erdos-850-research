// Independent check of the Stage 88 projective sieve.
// g++ -O3 -std=c++17 crosscheck88.cpp -o crosscheck88
// ./crosscheck88 > crosscheck88.csv
//
// No input data are needed. We generate the primes by trial division and
// enumerate sixth powers by taking the sixth power of every nonzero residue.
// The output counts reduced pairs (6B,u), triples (6B,u,d), and full rows.
// Lean verifies the exclusion separately, without reading this output.

#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

using i64 = std::int64_t;
constexpr std::array<int, 11> periods = {
    24, 48, 240, 720, 5040, 15120, 166320, 332640, 665280, 1330560, 2661120
};
constexpr int limit = 40000;

int power(i64 base, int exponent, int p) {
    i64 result = 1;
    for (; exponent; exponent /= 2, base = base * base % p) {
        if (exponent % 2) result = result * base % p;
    }
    return int(result);
}

bool prime(int n) {
    for (int i = 2; i * i <= n; ++i) {
        if (n % i == 0) return false;
    }
    return n >= 2;
}

struct Row { int B, u, d, A, R, T; };

// For s a nonzero sixth power, test
//   Y = 1 + 2^A s,    z = 3^T Y^u - 1,
//   Y z != 0,         z^(6B) = 64^R s^d     modulo p.
// Exponentiation tables are reused while the parameters remain unchanged.
struct Field {
    int p, n;
    std::vector<int> sixth, three, sixtyFour, yPower, zPower, sPower;
    int lastA = -1, lastU = -1, lastB = -1, lastD = -1;

    explicit Field(int ell) : p(ell), n(ell-1), three(n), sixtyFour(n), zPower(p) {
        std::vector<bool> seen(p);
        for (int i = 1; i < p; ++i) {
            const int s = power(i, 6, p);
            if (!seen[s]) sixth.push_back(s);
            seen[s] = true;
        }
        if (seen[0] || int(sixth.size()) != n / std::gcd(n, 6))
            throw std::runtime_error("Wrong sixth-power image");
        yPower.resize(sixth.size());
        sPower.resize(sixth.size());
        three[0] = sixtyFour[0] = 1;
        for (int i = 1; i < n; ++i) {
            three[i] = 3 * three[i-1] % p;
            sixtyFour[i] = 64 * sixtyFour[i-1] % p;
        }
    }

    bool accepts(const Row& r) {
        if (lastA != r.A || lastU != r.u) {
            lastA = r.A;
            lastU = r.u;
            for (std::size_t i = 0; i < sixth.size(); ++i)
                yPower[i] = power((1 + (1 << r.A)*sixth[i])%p, r.u, p);
        }
        if (lastB != r.B) {
            lastB = r.B;
            for (int z = 1; z < p; ++z) zPower[z] = power(z, 6*r.B, p);
        }
        if (lastD != r.d) {
            lastD = r.d;
            for (std::size_t i = 0; i < sixth.size(); ++i)
                sPower[i] = power(sixth[i], r.d, p);
        }
        const i64 a = three[r.T % n], b = sixtyFour[r.R % n];
        for (std::size_t i = 0; i < sixth.size(); ++i) {
            if (!yPower[i]) continue;
            const int z = int((a * yPower[i] + p - 1) % p);
            if (z && zPower[z] == b * sPower[i] % p) return true;
        }
        return false;
    }
};

bool shiftAllowed(const Row& row, int T, int M) {
    if (T % 8 || T % 3 == 0) return false;
    if (row.d % 3 == 0 && (row.u < 77 || (T + row.u) % M != 1)) return false;
    const int modulus = std::gcd(M, row.A == 1 ? 256 : 64);
    const int multiplier = row.A == 1 ? 96 : 24;
    return T % modulus == 0 || T % modulus == (multiplier * row.u) % modulus;
}

std::vector<Row> lift(const std::vector<Row>& rows, int prev, int M) {
    if (M % prev || M % 24) throw std::runtime_error("Incompatible periods");
    std::vector<Field> fields;
    // At an earlier prime, changing R by prev/6 changes the exponent
    // of 2 by prev. Changing T by prev preserves its power of 3 too.
    for (int p = 5; p <= limit; ++p) {
        if (M % (p-1) == 0 && (prev == 6 || prev % (p-1)) && prime(p))
            fields.emplace_back(p);
    }
    std::sort(fields.begin(), fields.end(), [](const Field& a, const Field& b) {
        return a.sixth.size() < b.sixth.size();
    });
    std::vector<Row> next;
    for (const Row& x : rows) {
        for (int T = x.T; T < M; T += prev) {
            if (!shiftAllowed(x, T, M)) continue;
            for (int R = x.R; R < M/6; R += prev/6) {
                Row t{x.B, x.u, x.d, x.A, R, T};
                if (std::all_of(fields.begin(), fields.end(),
                                [&](Field& field) { return field.accepts(t); }))
                    next.push_back(t);
            }
        }
    }
    return next;
}

void report(const std::vector<Row>& rows) {
    std::set<std::array<int, 2>> pairs;
    std::set<std::array<int, 3>> triples;
    for (const Row& r : rows) {
        pairs.insert({6*r.B, r.u});
        triples.insert({6*r.B, r.u, r.d});
    }
    std::cout << ',' << pairs.size() << ',' << triples.size() << ',' << rows.size()
              << std::endl;
}

int main() {
    // At period 6, an even shift prime to 3 has residue 2 or 4.
    std::vector<Row> rows;
    for (int u = 9; u < 315; u += 6)
        for (int A : {1, 5})
            for (int B = 1; 6*B*u < 1890; ++B)
                for (int d = 1; d < 6*B; d += 2)
                    if (std::gcd(B,d) == 1)
                        for (int T : {2, 4}) rows.push_back({B,u,d,A,0,T});
    int prev = 6;
    std::cout << "M,pairs,tuples,rows\n";
    for (int M : periods) {
        rows = lift(rows, prev, M);
        std::cout << M;
        report(rows);
        prev = M;
    }
    // Report the distribution before applying the height test.
    // These counts are independent diagnostics. The proof only needs inequalities.
    int n33 = 0, n129 = 0;
    for (const Row& x : rows) {
        if ((x.T + x.u) % periods.back() != 1330561)
            throw std::runtime_error("Unexpected t residue");
        n33 += x.u == 33;
        n129 += x.u == 129;
    }
    if (n33 != 98 || n129 != 6 || rows.size() != 104)
        throw std::runtime_error("Unexpected exponent distribution");
    std::cerr << "u=33: " << n33 << ", u=129: " << n129
              << ", all t = 1330561 mod 2661120\n";
    // Apply the Padé height test only at the final period.
    rows.erase(std::remove_if(rows.begin(), rows.end(), [](const Row& x) {
        return x.u >= 23 && (x.T + x.u) % periods.back() >= 21000;
    }), rows.end());
    std::cout << "after_height";
    report(rows);
    if (!rows.empty()) throw std::runtime_error("Unexpected surviving row");
}
