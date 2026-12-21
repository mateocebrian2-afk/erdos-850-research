# Linking support-prime exponent congruences to external moduli

21 December 2026 — proposed follow-up to the exact support-residue sieve.
Prepared with ChatGPT at the request of Luis Cebrian Fraile for Mateo Cebrian
Fraile's Erdős #850 project. No claim of a complete solution or human review.

## 1. Scope and prior results

The fixed-support uniqueness principle and baseline candidate enumeration are
from `PAIRWISE_SUPPORT_RANK.md` and `SMALLER_START_BOUND.md`.
The exact residue sets are defined in `SUPPORT_RESIDUE_SIEVE.md`.
The 2-primary discrete-log calculation and the **homogeneous joint support
congruence criterion already belong to Mateo's earlier work**; see
`legendre_rank_check.py`, in particular `two_log` and `lifted_matrices`.
Reusing that criterion in the smaller-start verifier is not a new theorem.

The proposed refinement is to tie candidate residues at an external prime
to the *same exponent variables* satisfying all support-prime congruences,
instead of checking arbitrary allowed residues at that prime independently.
Exponent-congruence coupling is a classical S-unit sieve principle (see
*Solving S-unit equations*, section 6,
https://www.uvm.edu/~cvincen1/files/preprints/vincent10.pdf).
No absolute priority for that generic technique or this application is claimed.

## 2. Simultaneous affine congruences

Suppose a known positive start x and a hypothetical different positive
start y have the same three prime supports S_i. Write

    z_{i,p} = v_p(y+i) - v_p(x+i), p in S_i.

The entries of z can be negative. A candidate squarefree-part triple F for
y specifies the parity w_{i,p} in {0,1} of z_{i,p}. Consequently

    z_{i,p} = w_{i,p} + 2 u_{i,p}, u_{i,p} in Z.

For an odd prime q in S_j, j != i, the distance |i-j| is 1 or 2,
so all p in S_i are units modulo q and

    product_{p in S_i} p^{z_{i,p}} = 1 mod q.

Write q-1 = 2^k h with h odd. Let L_q(a) be the discrete logarithm of
a^h in the cyclic subgroup of order 2^k of (Z/qZ)^*, calculated with
one fixed generator for each q. This is a homomorphism

    L_q(a b) = L_q(a) + L_q(b) mod 2^k.

The preceding congruences impose the simultaneous affine equations

    sum_{p in S_i} 2 L_q(p) u_{i,p}
       = -sum_{p in S_i} L_q(p) w_{i,p} mod 2^k.       (1)

These equations are a necessary condition on a single integer vector u_i.
Solvability is equivalent to w_i lying in the previously documented
lifted kernel; the control program checks that equivalence against
Mateo's implementation for every fixed-sieve survivor.

### Lemma: exact feasibility of mixed affine powers of two

Given any finite system a_r · u = b_r (mod 2^{k_r}), feasibility can be
decided by the following elimination:

1. Reduce coefficients and right side modulo the modulus. While all
   coefficients are even, divide the row and modulus by 2 if the right
   side is even; if it is odd, the system is inconsistent. Drop modulus 1.
2. Select a nontrivial row with largest modulus. It has an odd
   coefficient; invert it to solve for that pivot variable.
3. Substitute into every other row, whose modulus divides the pivot
   modulus. Normalize again and repeat.

Every step is an equivalence for integer solvability. After substitution,
any residual solution extends to a solution of the pivot congruence by
choosing the eliminated integer in its prescribed residue class. Thus
an inconsistent normalized row is the only obstruction and an empty
system is feasible. The program uses exact integers throughout.

### Lemma: affine image of a character

On a nonempty solution set of (1), the attainable values modulo 2^k of
any affine character c + a·u form a coset of an additive subgroup of
Z/(2^k). Indeed the solution set is a translate of the homogeneous
integer solution lattice, and the character is an affine homomorphism.
Each additive subgroup of this cyclic group consists of multiples of
2^r for some 0<=r<=k. The image is therefore exactly one residue
class modulo 2^r inside Z/(2^k).

To compute the image efficiently, test both next possible low-bit
extensions of the currently forced prefix by adding its character
equation modulo 2^h and invoking the feasibility lemma. If both extend,
the subgroup has step at most 2^{h-1}; the already forced prefix then
proves its step is exactly 2^{h-1}, and every higher extension occurs.
If only one extends, append that bit and continue. Feasibility guarantees
at least one extension. This uses at most 2k feasibility calls after
the base feasibility check; it is not exponential in 2^k.

## 3. Linking the external modulus

Choose an odd prime q outside the union of the three supports.
For a proposed start residue r modulo q, the three residues r+i
must be nonzero and the earlier exact support-residue sieve requires

    r+i in R(S_i,F_i;q), all i.

In addition, the same exponent vector u_i as in (1) must satisfy

    sum 2 L_q(p) u_{i,p}
        = L_q((r+i)/(x+i)) - sum L_q(p) w_{i,p} mod 2^k.   (2)

The fraction here is multiplication by a modular inverse, which exists
because q is outside every support. Equivalently, the target character
of (r+i)/(x+i) must be in the affine image computed above.

**Linked external-prime exclusion criterion.** If no r modulo q passes both
the exact residue condition and the linked affine character condition for
every coordinate, the candidate F is impossible at every height. This
follows directly from necessity of (1)–(2) for the actual residue of any
hypothetical y. A candidate passing the tests need not be realizable;
the screen does not enforce simultaneous exponent compatibility between
*different external primes*. It does enforce compatibility between each
external prime and all support primes for every coordinate.

The script tests external primes 5 through 257 with 4 dividing q-1
from a fixed listed selection, skipping those in the supports. These
are finite necessary tests, not an assertion of completeness.
The earlier exact-prime, prime-power and joint-modulus residue sieve
runs first.

## 4. Tests and controlled comparison

The affine solver was compared against brute-force enumeration on
700 mixed-modulus systems. The optimized affine image was compared
against direct enumeration on 350 further systems. The linked test
retained 2,000 actually realized triples, including singleton supports.
The initial direct character enumeration and optimized coset character
projection obtained identical results on all 100,000 tested starts.
These are finite regression checks, not a proof of the open problem.

On starts 1 through 100,000, the previous fixed-support residue sieve
leaves 2,385 candidate triples for 1,799 starts. The full linked sieve
leaves 213 triples for 186 starts, excluding another 2,172 triples
and certifying uniqueness for 1,613 additional starts. These figures
combine three effects; the homogeneous support criterion is upstream,
not new. The controlled comparison below separates those effects.


| Stage (same 100,000 starts) | Unresolved starts | Candidate triples |
|---|---:|---:|
| Fixed exact-residue sieve | 1,799 | 2,385 |
| Plus upstream lifted support criterion | 537 | 617 |
| Plus all selected external primes, without linkage | 505 | 581 |
| Plus external linkage to support-prime equations | 186 | 213 |

The controlled run rechecks the lifted feasibility result against the
original lifted kernels on all 2,385 candidate triples, and uses the
same external-prime list on both sides of the final comparison.
The linked step alone, beyond the upstream rank and the extra moduli,
eliminates 368 of 581 triples and resolves 319 of 505 starts (63.17%).
Thus the reduction is not explained by reusing the rank theorem or
simply adding more primes. See `linked_exponent_control.log`.
The original unoptimized experimental implementation agreed with the
optimized implementation on the full sample, as shown by
`linked_exponent_pilot.log` and `linked_exponent_verified.log`.

### Worked example: x=798, external q=29

The supports are ((2,3,7,19),(17,47),(2,5)); a different-start candidate
has F=(38,1,2). This candidate passes the fixed sieve, the upstream
lifted kernel, and all selected external moduli individually.

At q=29 the unlinked exact residue test admits just r=6 or 24 as the
start residue. The middle exponents z_17,z_47 are both odd, since
x+1=799=17*47 and F_1=1. The support prime 5 divides x+2 and y+2.
Because 17 and 47 are both 2 modulo 5 and 2 has order 4 there,

    z_17 + z_47 = 0 mod 4.

Hence z_17-z_47 = 2 mod 4. In (Z/29Z)^*, 17^7=12 and 47^7=17=12^(-1),
where 12 has order 4. Therefore

    ((y+1)/(x+1))^7 = 12^(z_17-z_47) = -1 mod 29.

But either allowed start residue gives y+1 congruent to 7 or 25,
and x+1=16 mod 29. Both (7/16)^7 and (25/16)^7 are 1 modulo 29,
a contradiction. This is a genuine linkage exclusion, without Pell.

## 5. Interval extension

The full run covers 11,000,001 through 12,000,000 in ten contiguous
blocks of 100,000, with no bound on a possible partner y. The code
inserts both new filters before the upstream exact Pell computations.

| First decisive stage | Starts |
|---|---:|
| Singleton-support exclusion | 179,718 |
| Upstream modular sieve | 759,174 |
| Fixed exact-residue sieve | 36,080 |
| Combined linked-exponent sieve | 22,297 |
| Upstream exact Pell checks | 2,731 |
| Unresolved | 0 |
| **Total** | **1,000,000** |

There were 121,995 baseline candidate triples, of which 37,826 passed
the first exact-residue sieve. The combined linked stage removed
34,554 of these, leaving only 3,272 candidates for the Pell test
(about 91.35% fewer in this interval). The remaining candidates were
excluded by 1,808 outside-prime tests, 1,462 Pell rank modular tests,
and 2 square-pair tests. No budget exhaustion was accepted as an
exclusion. The wrapper asserts full block coverage, exact stage totals
and zero unresolved candidates.

**Proposed computer-assisted partial result (pending review):**
No collision has a smaller start in [11,000,001,12,000,000]. Combined
with the preceding interval extension and Mateo's earlier claimed
bound, the proposed smaller-start bound is x>12,000,000.
This does not prove any unrestricted height bound or the full conjecture.
It also does not extend the pair-radical theorem. The new interval claim
depends on the upstream reductions and Pell implementation as well
as the residue and linked-exponent algorithms and full run. There
has been no independent full rerun of either million-start extension.

## 6. Reproduction

Python 3.10+ and standard library only. The interval wrapper uses
Linux multiprocessing with fork. Run without -O from repository root:

    python3 linked_exponent_sieve.py --selfcheck --hi 100000
    python3 linked_exponent_control.py --hi 100000
    python3 extend_linked_bound.py --lo 11000001 --hi 12000000 --workers 6

The complete log of the interval extension is
`linked_exponent_extension.log`. The control and test logs are named
above. The logs are execution records rather than standalone per-candidate
certificates; independent mathematical review and full recomputation are
recommended before an external submission.

## 7. Next work

* Couple pairs (or sets) of external-prime constraints on the same
  exponent vector, rather than coupling each external prime separately
  to the support-prime system.
* Explore adaptive choice of primes and the structure of the 186
  surviving starts in the sample. This is a sample, not a population
  fraction or a prediction of success on the unrestricted problem.
* Consider an independently implemented interval verifier and
  certificate format before further increases in height.
