# Simultaneous mixed exponent certificates for Erdős #850

Contribution prepared with ChatGPT at the request of Luis Cebrian Fraile for
Mateo Cebrian Fraile's project. The base revision is ae0dcc1. This is a
finite comparison and a limitation of a particular sieve. The general
question and priority of this application remain open.

## Result and interpretation

On the first 100,000 positive starts, the earlier linked sieve leaves
213 candidate squarefree-part triples F at 186 distinct starts x. The
attached certificates exclude all 213 by simultaneous congruences.
This avoids candidate-specific Pell computations on this sample.
The candidate generator still relies on the upstream prime-power
exclusion and Størmer separation. The interval was already covered by
the smaller-start theorem. No extension of the 12 million bound is claimed.

## Certificate rule

Let S_i be the support of x+i. For a hypothetical y with the prescribed
supports and squarefree parts F_i, choose an even period E. For each
p in S_i take the representative a_p in [1,E] of its exponent in y+i
modulo E. Its parity must equal the indicator of p dividing F_i.
Put Z_i equal to the product of p raised to these representatives.
Then y+i = Z_i times an E-th power. The representative must be shared
across every modulus in the row.

For an odd prime q define h=(q-1)/gcd(E,q-1). Every unit raised to E*h
is 1 modulo q. Thus for q in S_j with j different from i we require

    Z_i^h = (i-j)^h mod q.

Indeed the two coordinates are separated by at most two, so all
relevant bases are units. For each external prime q outside the union
of the supports we also require a common r in [1,q-3] satisfying

    Z_i^h = (r+i)^h mod q   for all i.

The range excludes precisely the three zero positions. The actual
r=y mod q would work. If the intersection of surviving representative
triples is empty, the candidate is impossible at any height.
Representatives can differ between trials with different periods.
An inconclusive or oversized trial always leaves the candidate open.

Each numeric row of mixed_sieve.log has fields x F0 F1 F2 E followed
by the external primes that reduced the remaining set. Omitted
external tests left that set unchanged. All odd cross-support primes
are implicit. The independent replay uses representatives in [0,E-1]
and directly enumerates unit E-th powers. Changing a representative
by E multiplies a unit by an E-th power, preserving membership.
The replay uses trial division and imports no project code.

| First successful period | Candidate triples |
|---|---:|
| 4 | 160 |
| 8 | 9 |
| 12 | 39 |
| 14 | 1 |
| 20 | 3 |
| 22 | 1 |

The order of trials matters. The first two periods leave 44 triples.
These counts concern the stated implementation and its resource cap.

## Why powers of two can stall

Suppose a positive t has each support contained in S_i at the corresponding
position and sf(t+i)=F_i. Suppose also that for every odd q in S_j and
i different from j, writing q-1=2^k h with h odd, we have

    (t+i)^h = (i-j)^h mod q.

Then no pure power-of-two period in the certificate rule above can
exclude F, regardless of how many external primes are used.

To see this, take the actual exponents of t+i, assigning zero to absent
primes, and reduce modulo E=2^d with even E. For the cross-support
tests the required exponent (q-1)/gcd(E,q-1) is a multiple of h.
For each external prime choose r=t mod q. All three terms are units
by containment and the same representatives work throughout.
Replacing zero exponents by E causes no change to the tested powers.
For any finite set of external primes, one can even preserve the exact
external residues and insert all missing support primes by increasing
their zero exponents by a common multiple of E and all external q-1.
This last observation concerns modular conditions alone. The three
integers so produced need not be consecutive.

The script subset_witness.py records 43 such triples among the 213,
with columns x F0 F1 F2 t and t at most 134. Each has a strict support
inclusion at some coordinate. For example, x=248 and t=8 have the
candidate F=(2,1,10). Missing primes include 31 and 83. Period 12 with
external primes 13 and 37 excludes this candidate. This limitation
applies specifically to the stated tests. It does not cover arbitrary
sieves using more information at support primes. No conclusion about
the necessity of odd factors for the other 170 triples follows.

## Reproduce from repository root with Python 3.10+ and assertions enabled

    python3 mixed_sieve.py > rerun.log && diff -u mixed_sieve.log rerun.log
    python3 check_mixed.py
    python3 subset_witness.py > witnesses.log && diff -u subset_witness.log witnesses.log

The first command regenerates the survivor list using the upstream
filters and checks the expected counts. The second independently
replays the 213 recorded exclusions and retains 200 realized controls.
It does not independently establish completeness of the upstream
candidate generation. The third checks the stated limitation on the
recorded candidates. External mathematical review is pending.
