# Exact support-residue sieve for Erdős problem 850

21 December 2026 — proposed contribution to Mateo Cebrian Fraile's research project.
Prepared with ChatGPT at the request of Luis Cebrian Fraile.
No claim of a complete solution, human peer review, or priority for modular sieving.

## Scope and dependencies

The upstream repository is
https://github.com/mateocebrian2-afk/erdos-850-research .
This contribution was developed against commit
`7a5a31b31ad1af5149bcad0298321f390c992960`, using its unmodified
`verify_smaller.py` (Git blob `2aa79f0e2badf5bcf37b5dbe685791de876f1708`).
The mathematical dependencies are the prime-power exclusion, Størmer
pair-product squareclass separation, Legendre candidate enumeration
and the exact Pell checks in upstream `SMALLER_START_BOUND.md`.
The original smaller-start bound of 10,000,000 is not assumed to verify
the new interval; it is needed only for a combined statement about
all starts from 1 to the new endpoint.

Generic S-unit modular sieves are classical; for example, see
_Solving S-unit equations_, section 6,
https://www.uvm.edu/~cvincen1/files/preprints/vincent10.pdf .
Størmer's theorem is presented in M. Klazar (2010), Theorem 2,
https://kam.mff.cuni.cz/~klazar/stormer.pdf .
The contribution proposed for review is the application of exact
support-residue sets, under prescribed exponent parities, to the
existing #850 verifier, with a controlled comparison and an interval
extension. Absolute novelty has not been established.

## 1. Exact residues rather than arbitrary square factors

Let S be a finite set of primes. For a squarefree divisor F of the
product of S, let epsilon_p be 1 if p divides F and 0 otherwise.
Let e0(p) be 1 if epsilon_p=1 and 2 otherwise.
For any integer modulus m>=2, define

    P(p,F;m) = { p^(e0(p)+2k) mod m : k>=0 },
    R(S,F;m) = { product of r_p mod m : r_p in P(p,F;m) for p in S }.

The empty product is 1. Then **R is exactly the set of residues of
positive integers n with support S and squarefree part F**.

Proof. Each such n has unique positive prime exponents e_p with
e_p=e0(p)+2k_p, k_p>=0, so its residue lies in R. Conversely, choose an
exponent realizing each residue r_p and multiply the corresponding
prime powers. This gives a positive integer with precisely the
prescribed support and parity. There is no bound on its size.

The computation of P terminates: start at p^e0 mod m and multiply by
p^2 mod m, stopping when a residue repeats. The update is deterministic
on a finite set of m residues, so the first repetition certifies that
every possible residue has been visited. This also handles nonunits
(e.g. p dividing a prime-power modulus). Obtain R by multiplying the
finite sets one prime at a time, reducing modulo m.

When all support primes are units modulo m, the same statement is
the coset formula

    R(S,F;m) = F * < p^2 : p in S > in (Z/mZ)^*.

In particular, this set is contained in the set of all residues F*u^2
with the correct divisibility pattern, which was the earlier local
screen. The containment can be strict. Computing a composite
modulus also retains correlations across its prime-power factors:
the exponent for a given p must be the same in every component.

## 2. Necessary condition for a collision and fixed-support criterion

For a fixed triple S=(S_0,S_1,S_2), suppose a positive start y realizes
S and has squarefree parts F_i=sf(y+i). For every tested m,

    exists r mod m:
        r in R(S_0,F_0;m),
        r+1 in R(S_1,F_1;m),
        r+2 in R(S_2,F_2;m).

If no such r exists for just one m, the candidate F is impossible at
every height. This is a necessary condition, not a sufficient one.

For a known start x, the upstream pairwise Størmer lemma forces the
three squareclasses sf((x+i)(y+i)) to be pairwise distinct for any
different start y with the same supports. The cross-support Legendre
equations and baseline square tests in `verify_smaller.candidates`
therefore cover every possible different y. Applying the exact
residue test to each such candidate preserves every genuine collision.
If no candidate survives, x is the only positive start with those
supports (no upper bound on the other start). This uniqueness assertion
does not require the prime-power exclusion if all candidate triples are
enumerated; the interval run uses the upstream prime-power theorem
to skip starts with a singleton support.

A general fixed-support counting corollary: let C be the finite set of
all squarefree triples supported on S which pass any chosen collection
of residue tests (and any other proven necessary conditions).
For each i<j, every actual start maps into
the set {sf(F_i F_j): F in C}. The pair-squareclass map is injective by
Størmer for fixed S, so the number of actual starts is at most the
minimum of the cardinalities of these three sets. This can sharpen
the upstream linear rank bound by discarding non-realizable local
parity patterns; it is not an unrestricted height estimate.

## 3. Two exact worked examples

### x=774: strict improvement at the very same prime modulus

The supports are ((2,3,43),(5,31),(2,97)). Upstream candidate enumeration
leaves exactly F=(6,1,194) for a distinct partner. At modulus 13 the
exact sets are

    R_0 = {2,5,6,7,8,11}
    R_1 = {1,12}
    R_2 = {1,3,4,9,10,12}.

The middle condition forces r=0 or r=11. The former is absent from R_0;
the latter forces r+2=0, absent from R_2. Thus this candidate is
impossible. The arbitrary-square screen instead admits the consecutive
residues (2,3,4) at modulus 13. This is a strict improvement without
adding a new modulus or invoking a Pell computation.

### x=1040: compatibility across coprime components

For S=((2,5,13),(3,347),(2,521)), one of the baseline candidates is
F=(5,1,1042). This candidate passes the exact residue tests separately
modulo 8, 9 and 5, but fails modulo their product 360:

    R_0 = {20,80,140,200,260,320}
    R_1 = {9,81}
    R_2 = {88,112,208,232,322,328,352}.

No r in R_0 has r+1 in R_1 and r+2 in R_2. This explicitly illustrates
the benefit of testing the composite modulus, not just its individual
prime powers.

## 4. Controlled experiment on 100,000 starts

The upstream baseline uses the prime-power exclusion, cross-support
Legendre constraints, pair-squareclass separation, and arbitrary
square residue tests. This is its modular stage before Pell checks.

| Result | Starts | Candidate triples |
|---|---:|---:|
| Unresolved after the upstream modular stage | 4,687 | 7,815 |
| Unresolved using arbitrary-square residues on all new moduli | 4,687 | 7,815 |
| Unresolved using exact support-residue sets on those same moduli | 1,799 | 2,385 |
| Newly resolved by exact residues | 2,888 | 5,430 eliminated |

There are 27,811 singleton/empty-support exclusions, and among the
72,189 remaining starts, 67,502 were already excluded by upstream's
modular stage. The new stage eliminates 61.62% of unresolved starts and
69.48% of candidate triples. Candidate counts and start counts are
different quantities. The first failing exact test accounts for
3,390 exclusions at primes, 974 at prime powers, and 1,066 at composite
moduli. The controlled comparison uses precisely the same modulus
list for both residue constructions; all 7,815 baseline candidate
triples pass the expanded arbitrary-square test.

See `support_residue_pilot.log` and `support_residue_comparison.log`.
These counts do not estimate the proportion of all possible
support patterns or establish any infinite-family collapse.

## 5. Interval extension

The computations cover the entire interval 10,000,001 through
11,000,000, with no bound on a possible partner y. The first 100,000
starts were verified in a sequential run; the remaining 900,000 were
verified in nine contiguous blocks using six workers. The scripts use
the exact same prime-power theorem and Pell elimination routine as
upstream, with the exact residue sieve inserted before Pell.

| First decisive stage | Starts |
|---|---:|
| Singleton-support exclusion | 180,811 |
| Upstream modular sieve | 758,135 |
| New exact residue sieve | 36,180 |
| Upstream exact Pell checks | 24,874 |
| Unresolved | 0 |
| **Total** | **1,000,000** |

There were 120,436 baseline candidate triples. The new residue sieve
excluded 83,534 (51,554 at prime moduli, 15,852 at prime powers, and
16,128 at composite moduli); the remaining 36,902 were excluded by the
upstream exact checks (18,051 outside-prime tests, 18,700 modular Pell
rank tests, 151 square-pair tests). No continuation budget exhaustion
was treated as an exclusion. The wrapper asserts full block coverage
and zero unresolved candidates.

**Proposed computer-assisted partial result (pending review):**
No collision has a smaller start in [10,000,001,11,000,000].
Combined with the upstream claimed theorem for x<=10,000,000, this
would extend the smaller-start exclusion to x>11,000,000.
This does not extend the bound on pair radicals, and the general
conjecture is open. The proof of the interval claim depends on the
upstream mathematical reductions, the correctness of their implementation,
the new exact residue argument, and the reported full computation.

## 6. Reproduction and tests

Extract these new files into the root of the pinned upstream tree.
No upstream file is modified. Python 3.10+ and standard library only.
Use Linux for the multiprocessing wrapper (fork); do not use -O.
Commands:

    python3 support_residue_sieve.py --selfcheck --hi 100000
    python3 compare_square_sieve.py --hi 100000
    python3 support_residue_sieve.py --lo 10000001 --hi 10100000 --pell
    python3 extend_bound.py --lo 10100001 --hi 11000000 --workers 6
    python3 test_support_residue_sieve.py

The regression tests checked small residue systems exhaustively,
2,000 actual starts, 500 further random residue systems using an
explicit-power oracle, and both worked examples. They also ran the
unmodified upstream verifier on 5,000 starts in the extension
and obtained zero unresolved. These are regression and cross-check
tests, not an independent run of the entire one-million interval.

The logs contain the complete counts of each stage and full block
coverage. They do not contain a per-candidate standalone certificate.
A second full run and external mathematical/code review are advisable
before public submission.

## 7. Next work

1. Reproduce the full interval independently, with direct residue
   enumeration or a separate exact implementation.
2. Investigate which surviving parity triples resist the joint moduli
   and build adaptive moduli from the supports, rather than increasing
   height alone.
3. Study the unresolved odd gap-two matches (the latest upstream
   structural target). The present sieve does not prove their absence.
4. Only after independent review, update the upstream README and decide
   whether to submit this as an incremental partial result or combine
   it with later work. No external catalog submission has been made; this contribution is in
   a separate review branch.
