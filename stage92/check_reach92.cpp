// Independent external check for Stage 92. All bounds and residues are exact.
// Build and run from stage92 with GMP development headers:
//   g++ -O3 -std=c++17 -pthread check_reach92.cpp -lgmpxx -lgmp -o check_reach92
//   ./check_reach92 > reach92.log
//
// Write C=7573500, P=p^100, B=b^20. For p|b, both entries would be
// divisible by p^20, which cannot divide their difference 1 or 2.
// For b=1, z+d >= P already gives (z+d)^7 > C^20.
//
// Otherwise put t=B^(-1) mod P. The smallest possible upper entry is
//   B*(d*t mod P)              when P|z,   B|z+d,
//   B*(P-(d*t mod P)) + d      when P|z+d, B|z.
// Both residues are positive because d<P and t is a unit. Both minima
// are attainable with positive z since B>d. Larger admissible entries
// increase the seventh power, so testing the minima is sufficient.
//
// In either orientation z+d >= B*k. The required bound would imply
// B^7*k^7 <= C^20*B^6, so k^7*B <= C^20. Thus k <= floor((C^20)^(1/7)). We first use this
// universal bound and then test the original inequality for any survivors.
// Batch inversion saves divisions. Every inverse is verified separately.

#include <gmpxx.h>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

namespace {
constexpr unsigned long C = 7573500;
constexpr unsigned long batch = 2048;
using Count = std::uint64_t;
struct Stats {
    Count common = 0, units = 0, screened = 0, direct = 0, failures = 0;
    std::vector<std::string> examples;
};

mpz_class power(unsigned long x, unsigned long n) {
    mpz_class result;
    mpz_ui_pow_ui(result.get_mpz_t(), x, n);
    return result;
}

const mpz_class bound = power(C, 20);

void check_range(unsigned p, unsigned long lo, unsigned long hi, Stats& stats) {
    const mpz_class P = power(p, 100);
    mpz_class limit;
    mpz_root(limit.get_mpz_t(), bound.get_mpz_t(), 7);
    if (P <= limit || power(p, 20) <= 2)
        throw std::logic_error("size test failed");
    std::vector<unsigned long> base(batch);
    std::vector<mpz_class> B(batch), prefix(batch+1);
    prefix[0] = 1;
    mpz_class suffix_inv, t, verify, r, complement, upper, seventh, b120;
    for (unsigned long first = lo; first < hi; first += batch) {
        unsigned n = 0;
        for (auto b = first; b < first+batch && b < hi; ++b) {
            if (b % p == 0) {
                ++stats.common;
                continue;
            }
            base[n] = b;
            mpz_ui_pow_ui(B[n].get_mpz_t(), b, 20);
            prefix[n+1] = (prefix[n] * B[n]) % P;
            ++n;
        }
        // At the start of reverse step i, suffix_inv is the inverse
        // of prefix[i+1]. Multiplying by prefix[i] yields B[i]^(-1).
        if (!mpz_invert(suffix_inv.get_mpz_t(), prefix[n].get_mpz_t(), P.get_mpz_t()))
            throw std::logic_error("batch product is not a unit");
        for (unsigned j=n; j>0; --j) {
            const unsigned i = j-1;
            t = (prefix[i] * suffix_inv) % P;
            suffix_inv = (suffix_inv * B[i]) % P;
            verify = (t * B[i]) % P;
            if (verify != 1) throw std::logic_error("incorrect modular inverse");
            ++stats.units;
            r = t;
            for (unsigned d=1; d<=2; ++d) {
                if (d == 2) {
                    r += t;
                    if (r >= P) r -= P;
                }
                if (r <= 0 || r >= P) throw std::logic_error("invalid residue");
                complement = P - r;
                auto test = [&](const mpz_class& k, bool lower) {
                    if (k > limit) {
                        ++stats.screened;
                        return;
                    }
                    ++stats.direct;
                    upper = B[i] * k;
                    if (lower) upper += d;
                    mpz_pow_ui(seventh.get_mpz_t(), upper.get_mpz_t(), 7);
                    mpz_pow_ui(b120.get_mpz_t(), B[i].get_mpz_t(), 6);
                    if (seventh > bound * b120) return;
                    if (++stats.failures > 10) return;
                    const mpz_class z = upper-d;
                    stats.examples.push_back("p=" + std::to_string(p) +
                        " b=" + std::to_string(base[i]) + " d=" + std::to_string(d) +
                        (lower ? " b^20|z" : " b^20|z+d") + " z=" + z.get_str());
                };
                test(r, false);
                test(complement, true);
            }
        }
        if (suffix_inv != 1) throw std::logic_error("batch did not close");
    }
}
} // namespace

int main() {
    constexpr std::array<unsigned,9> primes{2,3,5,7,11,13,17,19,23};
    Count total_common=0, total_units=0, total_direct=0, total_failures=0;
    mpz_class limit;
    mpz_root(limit.get_mpz_t(), bound.get_mpz_t(), 7);
    std::cout << "Exact GMP check of (z+d)^7 <= 7573500^20*b^120\n"
              << "1 <= b <= 7573500, d in {1,2}, both orientations\n"
              << "Universal upper bound for k = " << limit << '\n';
    for (const auto p : primes) {
        std::array<Stats,2> stats;
        const auto mid = C/2+1;
        std::thread worker(check_range, p, mid, C+1, std::ref(stats[1]));
        check_range(p, 2, mid, stats[0]);
        worker.join();
        const auto sum = [&](Count Stats::*field) {
            return stats[0].*field + stats[1].*field;
        };
        const auto common=sum(&Stats::common), units=sum(&Stats::units),
            screened=sum(&Stats::screened), direct=sum(&Stats::direct),
            failures=sum(&Stats::failures);
        if (common != C/p || common+units+1 != C || screened+direct != 4*units)
            throw std::logic_error("incomplete coverage");
        std::cout << "p=" << p << "  b=1 excluded  multiples=" << common
                  << "  units=" << units << "  residues=" << 4*units
                  << "  direct=" << direct << "  survivors=" << failures << std::endl;
        for (const auto& s : stats)
            for (const auto& row : s.examples) std::cout << row << '\n';
        total_common += common;
        total_units += units;
        total_direct += direct;
        total_failures += failures;
    }
    const Count pairs = primes.size()*C;
    std::cout << "All pairs (p,b) = " << pairs << '\n'
              << "Excluded by b=1 = " << primes.size() << '\n'
              << "Excluded by p|b = " << total_common << '\n'
              << "Unit pairs with b>=2 = " << total_units << '\n'
              << "Signed residues checked = " << 4*total_units << '\n'
              << "Direct seventh-power comparisons = " << total_direct << '\n'
              << "All cases including both shifts and orientations = " << 4*pairs << '\n'
              << "Survivors = " << total_failures << '\n'
              << (total_failures ? "FAIL" : "PASS") << '\n';
    return total_failures ? 1 : 0;
}
