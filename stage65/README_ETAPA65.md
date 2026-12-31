# Stage 65 — Exact coupling of the inverse p/q projectors

31 December 2026. **Partial research on restricted Family850, not a
resolution of Erdős #850**. In the inverse orientation we inherit

    X = 2^a p^b,  X+1 = 3q
    Y = 2^c p^d,  Y+1 = 3^t q^u
    c<a, (u+2)b<d, 6|b, b>0,
    gcd(a,b)=gcd(c,d)=1, gcd(d,6)=1,
    3<=u<t/2, t<2p, gcd(t,u)=1, p not dividing t-u,
    p and q prime, p>10^8, q>p^b,
    p^5 divides 3^(p-1)-1.

The normalized variables from stages 61–64 are
g=gcd(b,d), B=b/g, D=d/g and J=aD-cB>0, with
2^J Y^B=X^D. The cubic strip and primitive inputs of the dual projector
are inherited; the new results explicitly state the necessary hypotheses.

## 1. Recover B, g, c, d without enumerating divisors of b

The q-side projector from stage 64 returns at most one pair J,D for a
fixed q. Given the left parameters a,b, define E=aD-J.
The determinant identity gives E=cB, while b=gB and gcd(g,c)=1
because g divides d and gcd(c,d)=1. Consequently

    B = gcd(b,E),   g=b/B,   c=E/B,   d=gD.

This direct gcd identity excludes any incompatible normalized result.
There is no remaining divisor search for B or g. Moreover 6 divides B,
D and g are coprime to 6, and B is coprime to J (from gcd(a,b)=1 and
gcd(B,D)=1). Together with the prior gcd(D,J)=1, gcd(J,BD)=1 and
gcd(J,6)=1. The inverse inequality becomes the stronger directly
projected bound

    (u+2)B < D.

Normalize65.lean proves these exact recovery and primitive statements.

## 2. A determinant whose valuations recover the actual shifts

Define the positive determinant difference

    Delta = X^D - 2^J = 2^J (Y^B-1).

At any odd prime l dividing Y+1, the evenness of B gives, by LTE,

    v_l(Delta) = v_l(Y+1) + v_l(B).

Proof: write B=2k. As l divides Y+1 and does not divide Y-1 or
Y, apply odd-prime LTE to (Y^2)^k-1. The factorization
Y^2-1=(Y+1)(Y-1) has valuation v_l(Y+1), and 2 is a unit.
This equality needs no right equation, only the normalized mixed
identity and the indicated sign.

For a genuine solution q does not divide B (B<=b<q), so

    u = v_q(Delta),
    t = v_3(Delta) - v_3(B).

Importantly, both shifts are reconstructed from the q-side determinant
pair and the left parameters, independently of the p-side rational
reconstruction. The p-side order and continued fractions from stage 63
must return these precise same numbers. The determinant valuations can
be evaluated by modular exponentiation, without constructing its full
integer value. DetValuations65.lean and reconstructedAll65 in
JointCertificate65.lean establish these equalities.

## 3. Necessary AND sufficient joint certificate

For positive candidate parameters put M=3^t q^u and Y=2^c p^d.
The normalized identity is enforced by J+cB=aD and dB=bD.

Check the two cheap signs

    q | Y+1,   3 | Y+1

and the four modular divisibilities

    p^d | M-1,
    2^c | M-1,
    q^u | Delta,
    3^(t+v_3(B)) | Delta.

Assuming p,q are primes of the inherited sizes, B even and
0<B<q, c>=3, t,u>0, these are **equivalent** to the actual right
equation Y+1=M. Necessity follows from the actual equation and the
valuation identities. For sufficiency, the determinant valuations
give q^u | Y+1 and 3^t | Y+1 after subtracting the correct
v_l(B). Coprimality yields M | Y+1. The p/2 conditions similarly
give Y | M-1. Positivity (M>1) implies Y <= M-1 and M <= Y+1,
so equality follows without any real-height estimate.

This is not just a collection of local necessary conditions.
A passing six-test certificate, under the explicit assumptions,
proves the exact equality of the two integer sides.

joint65.py implements the two projectors, gcd reconstruction,
primitive restrictions, exact determinant valuation agreement with the
p-side shifts, and the final joint certificate. It takes the primality
checker as an explicit input; callers must supply certified primality
before interpreting a positive result as proof. Its modular tests avoid
forming the full sides or determinant, though the moduli themselves can
still be huge. The previous Bennett coprimality and other inherited
strip conditions are used as filters. No feasible global search or
actual inverse solution is claimed.

## 4. A much stronger external lower bound on p

The earlier internally verified threshold p>10^8 can be strengthened
using published exhaustive work instead of repeating an enormous scan.

Dorais and Klyve (2011), section 4.1 of *A Wieferich Prime Search up to
6.7 x 10^15*, report the base-3 search through
(2*3*5*7*11*13*17*19*23*29)*150000 = 970453984500000 with
no additional base-3 Wieferich primes. Katz's *Wieferich Past and Future*
identifies the two known primes as 11 and 1006003. Both are excluded
by our earlier p>10^8; direct modular checks also show they have
valuation exactly two, not the required five.

Consequently, using the published complete search as an explicitly
named external premise, the inherited p^5 divisibility implies

    p > 970000000000000 = 9.7 x 10^14,
    q > (970000000000000)^6.

This increases the previously compiled lower bound by almost seven
orders of magnitude. It is not a new local exhaustive computation.
ExternalMirimanoff65.lean proves the bridge with the published
finite search as an explicit proposition; no new Lean axiom is declared.

Sources:
- F. G. Dorais and D. Klyve, J. Integer Sequences 14 (2011), 11.9.2,
  section 4.1 and table 2: https://cs.uwaterloo.ca/journals/JIS/VOL14/Klyve/klyve3.pdf
- N. M. Katz, *Wieferich Past and Future*, section 1:
  https://web.math.princeton.edu/~nmk/wieferich38.pdf

The two known residues and exact endpoint arithmetic were checked
independently in mirimanoff65.log. The published exhaustive search was
not re-run.

## 5. Verification and limitations

Lean 4.24.0, Mathlib v4.24.0 commit f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
Four new modules compiled. See BUILD_RESULT65.txt for the axiom reports.
The algebraic and valuation proofs use standard Mathlib (including LTE);
the external published search is an explicit hypothesis only of the
last module. No proof of the complete original structural chain is
claimed here.

Synthetic audit: 7,512 normalized gcd reconstructions, 9,682 exact
odd-prime valuation checks, 2,511 joint certificate comparisons plus
19 artificial positive instances and 36 mutated negative instances.
These test the arithmetic, not the real p>10^8 family. All passed.

The combined certificate provides a precise target for future work:
show that equality of the independent shift reconstructions, and
the normalized pair constraints, is impossible. The external prime
lower bound and exact reconstruction materially reduce the shape of
this target, but no universal contradiction has yet been obtained.
