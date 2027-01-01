// Independent exact arithmetic check of Stage92.Reject92 in Reduce92.lean.
// Reproduce from stage92 on a 64-bit Linux system with GMP development headers.
//   g++ -O3 -std=c++17 -pthread check_pairs92.cpp -lgmpxx -lgmp -o check_pairs92
//   ./check_pairs92 > pairs92.log
// Exit status is zero exactly when every test succeeds.
//
// The cap M = 7573500^2 * (a*b*c)^6 increases with c. Except for (4,3)
// we test c=b-1 even if it is not coprime to a. This enlarges the range.
// For (4,3), c < 3 and gcd(4,c)=1 force c=1. In either orientation,
// u=a^21 divides a positive integer at most M, so u <= M is necessary.
// For fixed a, cmax(b) is nondecreasing. After the first failed size
// test in descending b, every smaller b can therefore be skipped.
//
// Let v=b^21 and t=u^(-1) mod v. For each d in {1,2} the least positive
// representatives r=d*t mod v and v-r are both nonzero, since v>d.
//   z+d=u*k, v|z   gives k=r    mod v, and z+d >= u*r.
//   z=u*k, v|z+d   gives k=-r   mod v, and z+d >= u*(v-r)+d.
// Both minima are attained with z>0, since u>d. GMP computes both
// extrema exactly. If either is <= M we report the pair for inspection.
// This is an external finite check and does not discharge a Lean axiom.

#include <gmpxx.h>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <thread>
#include <vector>

namespace {
constexpr unsigned max_a = 38565;
constexpr unsigned long C = 7573500;
using Count = std::uint64_t;
std::vector<mpz_class> power21(max_a + 1), cap_factor(max_a + 1);

struct Stats {
    Count total = 0, too_large = 0, common_factor = 0, tested = 0;
    Count failures = 0;
    std::vector<std::string> examples;
};

void prepare() {
    for (unsigned i = 2; i <= max_a; ++i) {
        mpz_ui_pow_ui(power21[i].get_mpz_t(), i, 21);
        mpz_ui_pow_ui(cap_factor[i].get_mpz_t(), 1UL*i*(i-1), 6);
    }
}

void check(unsigned first, Stats& stats) {
    mpz_class base, M, inverse, r, value;
    for (unsigned a = first; a <= max_a; a += 2) {
        stats.total += a-2;
        const auto& u = power21[a];
        mpz_ui_pow_ui(base.get_mpz_t(), a, 6);
        base *= C;
        base *= C;
        for (unsigned b = a-1; b >= 2; --b) {
            const bool special = (a==4 && b==3);
            // 3^6 corresponds to b=3 and cmax=1.
            if (special) M = base * 729;
            else M = base * cap_factor[b];
            if (u > M) {
                stats.too_large += b-1;
                break;
            }
            if (std::gcd(a,b) != 1) {
                ++stats.common_factor;
                continue;
            }
            ++stats.tested;
            const auto& v = power21[b];
            if (!mpz_invert(inverse.get_mpz_t(), u.get_mpz_t(), v.get_mpz_t()))
                throw std::logic_error("unexpected noninvertible pair");
            for (unsigned d = 1; d <= 2; ++d) {
                r = inverse * d;
                if (r >= v) r -= v;
                if (r <= 0 || r >= v) throw std::logic_error("invalid residue");
                auto record = [&](const char* orientation) {
                    if (++stats.failures > 10) return;
                    stats.examples.push_back("a=" + std::to_string(a) +
                        " b=" + std::to_string(b) +
                        " cmax=" + std::to_string(special ? 1 : b-1) +
                        " d=" + std::to_string(d) +
                        " " + orientation + " z+d=" + value.get_str() +
                        " M=" + M.get_str());
                };
                value = u * r;
                if (value <= M) record("a^21 | z+d");
                value = u * (v-r) + d;
                if (value <= M) record("a^21 | z");
            }
        }
    }
}
} // namespace

int main() {
    prepare();
    std::array<Stats, 2> s;
    std::thread worker(check, 5, std::ref(s[1]));
    check(4, s[0]);
    worker.join();
    const auto sum = [&](Count Stats::*field) { return s[0].*field + s[1].*field; };
    const Count total = sum(&Stats::total), too_large = sum(&Stats::too_large),
        common_factor = sum(&Stats::common_factor), tested = sum(&Stats::tested),
        failures = sum(&Stats::failures);
    const Count expected = Count(max_a-2)*(max_a-1)/2-1;
    if (total != expected || total != too_large + common_factor + tested)
        throw std::logic_error("incomplete coverage");
    std::cout << "Stage92.Reject92 | exact GMP " << gmp_version << " | 2 threads\n"
              << "4 <= a <= 38565, 2 <= b < a, cmax=b-1 except (4,3) where cmax=1\n"
              << "M=7573500^2*(a*b*cmax)^6\n"
              << "All pairs (a,b) = " << total << '\n'
              << "Excluded by a^21 > M before gcd test = " << too_large << '\n'
              << "Remaining pairs with gcd(a,b) > 1 = " << common_factor << '\n'
              << "Coprime pairs checked by CRT = " << tested << '\n'
              << "CRT cases (two orientations, d=1 or 2) = " << 4*tested << '\n'
              << "Cases with positive z and z+d <= M = " << failures << '\n';
    for (const auto& stats : s)
        for (const auto& line : stats.examples) std::cout << line << '\n';
    std::cout << (failures ? "FAIL" : "PASS") << '\n';
    return failures ? 1 : 0;
}
