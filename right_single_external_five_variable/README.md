# Last odd-m rank-six chart: external 5 and a variable left prime

This continues [PR 242](../right_single_both_left_matveev/README.md) under the accumulated exact-six-support, odd-m, right-singleton reduction b=1. It is not a closure of this entire chart. We obtain height-independent parity and coprimality constraints, an effective bound on a non-Wieferich subcase, and a certified finite range in the remaining variable prime C.

## 1. Structural reduction

Write
\[
 3^cC^d+1=2^v r^a,\quad
 r-1=2^u3^eC^f,\quad
 X+1=s^i t^j,\quad Y+1=2r-1=s^k t^l.
 \tag{1}
\]
Here \(r,C,s,t\) are distinct odd primes different from 3 and5; c,d,e,f,i,j,k,l are positive, a is positive odd, v is positive even, \(u,v\ge2,\ r=1\bmod12\). All odd endpoint parts on the left are 3 modulo4, by the prior reciprocity reduction. Since C divides r−1 and the X left half, \(2^v=1\bmod C\); C≠3 implies v≠2, so v≥4. Because 5 is external, \(X=Y\bmod5\) and none of their three consecutive positions is 0 modulo5. Hence \(r=2\) or4 modulo5 and
\[
 2^v r^{a-1}=1\bmod5.
 \tag{2}
\]
In particular r=4 forces 4|v.

The X left half is 7 modulo8, so C=5 or7 modulo8, d is odd, and c is odd for C=5 modulo8 but even for C=7 modulo8. Use the mixed-parity Pell obstruction proved in [PR 220](../right_single_b1_one_five_pell_closure/README.md): the right halves r and \(r(2^{v/2}r^{(a-1)/2})^2\) forbid common squareclass for the two left halves. It rules out \(u\) even, f odd and e congruent to c modulo2.

Now apply quadratic characters modulo5, where both 2 and3 are nonresidues. In the following table QR/NR refers to C modulo5. The target character of either left half is positive when r=2, negative when r=4.

| C mod8 | r mod5 | C mod5 character | e | f | u |
|--|--|--|--|--|--|
| 5 | 2 | NR | odd | even | odd |
| 5 | 4 | QR | odd | even | even |
| 7 | 2 | QR | odd | even | odd |
| 7 | 4 | NR | odd | even | even |

For C=5 modulo8, e must be odd from the Y odd part modulo4. For r=2 the Y character says u+f odd; for r=4 it says u even. In either case f odd gives u even and common squareclass 3C, impossible. For C=7 modulo8, e+f odd. For r=2 the Y character gives u+e even, for r=4 it gives u even. In either case f odd gives e,u even and common squareclass C, impossible. Thus in all four cases e is odd and f is positive even, and \(r-1=6V^2\) if r=2 mod5 or \(r-1=3V^2\) if r=4 mod5.

The Y center is a nonresidue modulo5, hence not square. X center is 7 modulo8 and Y center 1 modulo8. If the two center prime residues modulo8 were independent in the group of odd residues, Y would have both exponents even and be square. Consequently one center prime s is 7 modulo8 and the other t is 1 or7 modulo8. Both center primes are 1 modulo3: if t=1 modulo8 then Y's s-exponent is even and t-exponent odd (nonsquareness), whereas X's s-exponent is odd. Using each center's residue 1 modulo3 in turn forces t=1 modulo3 and s=1 modulo3. If both are 7 modulo8, Y has both exponents odd and X exactly one odd. The same residue 1 modulo3 at X then Y implies the claim. This permits an inexpensive safe center-prime sieve in §4.

## 2. Unbounded exclusion of common factors of a and v

We claim gcd(a,v)=1. Otherwise choose an odd prime \(\ell\mid\gcd(a,v)\), since a is odd, and set \(W=2^{v/\ell}r^{a/\ell}\), divisible by4. The equation \(W^\ell-1=3^cC^d\) implies \(W=1\bmod3\). Write \(F=1+W+\cdots+W^{\ell-1}\).

If C also divided W−1, all prime factors of F would divide W−1, and F would be congruent to \(\ell\) modulo each such prime. Thus F would have only the prime factor \(\ell\), and \(\ell\mid W-1\). Expanding the sum modulo \(\ell^2\), using \(\ell\) odd, gives \(F=\ell\bmod\ell^2\), so F would equal \(\ell\); this contradicts F>\(\ell\). Therefore \(W-1=3^j\) for positive j. Since W=0 modulo4, j is odd. From 3^j+1=4 modulo8 we get \(v/\ell=2,\ W=4r^{a/\ell}\). But r=1 modulo4 forces W=4 modulo16; 3^j=3 modulo16 hence \(j=1\bmod4\). Reducing 3^j+1=4r^{a/\ell} modulo5 yields \(r^{a/\ell}=1\bmod5\). This is impossible for r=2 or4 modulo5 and odd \(a/\ell\). The contradiction uses no bound on external prime counts and no primitive-divisor theorem.

Also v is not a power of2. For v=2^k, the factors of 2^v−1 are 3,5 and \(2^{2^j}+1\) (j≥2) whose odd prime divisors have 2-order divisible by8, hence prime 1 modulo8. This is inconsistent with C>5 and C=5 or7 modulo8 dividing 2^v−1.

## 2.1. Exact restrictions at 3

The coprimality gcd(a,v)=1 has a further consequence. If 3 divides a, then 3 does not divide v. Since v is even the elementary lifting formula gives \(\nu_3(2^v-1)=1+\nu_3(v)=1\), whereas \(\nu_3(r^a-1)=e+\nu_3(a)\ge2\). The identity
\[
 3^c C^d=(2^v-1)+2^v(r^a-1)
\]
then forces c=1. Hence C=5 modulo8. Moreover d>f must hold, because otherwise \(3^c C^d\le3^e C^f<r-1\), impossible. In particular **C=7 modulo8 forces 3 not dividing a**.

If c>e then 3 does not divide a by the previous result, and the same identity gives \(\nu_3(2^v-1)=e\). If c<e, the valuation is c directly. Thus for c≠e,
\[
 \nu_3(v)=\min(c,e)-1.
\]
If d<f then c>e by size comparison. In particular d=1 entails 3 not dividing a and \(e=1+\nu_3(v)\) with \(\nu_3(v)\) even. For C=7 modulo8 the unequal parities imply c≠e; the parity of \(\nu_3(v)\) detects which exponent is smaller.

## 3. A general height bound and the Wieferich split

Use the two logarithmic forms of PR 242, replacing 5 by C. Set \(H=\log(2^v r^a)>1,\ B=2H,\ h=1+\log B\). The same coefficient and nonvanishing estimates hold without bounding C:
\[
 0<\Gamma_2=(c-ae)\log3+(d-af)\log C-(v+au)\log2<a/(r-1),
 \quad \Lambda_1=3^cC^d/(2^v r^a)-1=-e^{-H}.
\]
In the real rational case of [Bugeaud–Mignotte–Siksek, Theorem 9.4, printed p. 989](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf#page=21), the height product gives lower-bound constants \(3\cdot10^{11}\log C\) and \(3\cdot10^{13}\log C\log r\), respectively, times h (these exceed \(1.4\cdot30^{t+3}t^{4.5}\) times the relevant product of logs). Exactly as in PR 242, for r−1≥a use \(e^{\Gamma_2}-1<2a/(r-1)\) and for r−1<a the direct bound r≤2a. This yields
\[
 \log r<4\cdot10^{11}(\log C)h,\qquad
 H<3\cdot10^{13}(\log C)(\log r)h<1.2\cdot10^{25}(\log C)^2h^2. \tag{3}
\]
The following valuation split is unconditional:
* Since r=1 mod \(C^f\), \(C^{\min(d,f)}\mid2^v-1\).
* If d=1, f≥2 implies \(2^v-1=3^c C\bmod C^2\), so \(\nu_C(2^v-1)=1\) and C is not a base-2 Wieferich prime; furthermore C does not divide v.
* If d≥3, then \(\min(d,f)\ge2\). Put \(o=\operatorname{ord}_C(2)\), so o|v and o|C−1. For a non-Wieferich prime, \(\nu_C(2^o-1)=1\), and the elementary odd-prime lifting identity gives \(\nu_C(2^v-1)=1+\nu_C(v)\). In fact \(C^{\min(d,f)-1}\mid v\). In particular C|v.

Whenever C|v (even if it is Wieferich), \(C\le v<2H\), so (3) gives \(H<1.2\cdot10^{25}h^4\). This implies \(H<10^{33}\): otherwise with \(y=(H/10^{33})^{1/4}\ge1\), \(h=1+\log(2\cdot10^{33})+4\log y<81+4(y-1)\le81y\). But \(1.2\cdot10^{25}\cdot81^4<10^{33}\). Consequently \(C<2\cdot10^{33}\) in every d≥3 non-Wieferich case. This is an effective but not computationally exhausted bound. No claim is made about finiteness of Wieferich primes. Any unbounded family in (1) must have d=1 non-Wieferich, or d≥3 Wieferich with C not dividing v.

## 4. Certified range C≤10000

For C≤10000, \(\log C<10\), so the explicit constants for the two forms can be rounded to \(2\cdot10^{12}\) and \(2\cdot10^{14}\log r\). Thus \(\log r<3\cdot10^{12}h,\ H<6\cdot10^{26}h^2\), and the same cutoff argument yields \(H<10^{33}\).

The exact integer lattice certificate machinery and its proof are in PR 242, §§2–3. For each of the 621 primes C≤10000 that are 5 or7 modulo8, verify the three-logarithm lattice for bases 2,3,C, with the following coefficient and scale bounds (scale S in place of PR 242's C):
| B | S | conclusion |
|--:|--:|:--|
| \(2\cdot10^{33}\) | \(10^{110}\) | H<10^19 |
| \(2\cdot10^{19}\) | \(10^{70}\) | H<2*10^18 |
| \(4\cdot10^{18}\) | \(10^{67}\) | r<10^67 |

The updates are from \(H<2\cdot10^{14}(\log r)h\) using \(2\cdot10^{14}\cdot264\cdot81<10^{19}\) and \(2\cdot10^{14}\cdot168\cdot48<2\cdot10^{18}\). Bound r by S via the positive ordinary form \(\Gamma_2\). We then enumerate r−1=2^u3^eC^f with e odd, f even, u and r modulo5 from the table. Among these keep only r not divisible by a prime up to500 (unless equal to it), and only 2r−1 not divisible by a small prime outside the allowed center residue classes 1 modulo3 and 1 or7 modulo8. Both screens preserve every valid r.

For each remaining r, verify the four-log ordinary lattice (bases 2,3,C,r) with B=4*10^18, scale \(10^{100},10^{104}\), or \(10^{108}\), stopping at the first successful certificate. Exact acceptance verifies every lattice basis's inclusion and determinant, plus the squared Gram–Schmidt bounds by exact integer determinants. Any absent certificate is a hard failure. As in PR 242, the exact lower bound on \(|\log(1-e^{-H})|\) then yields \(H<\log S<260\). Thus c,d<520, \(3^c C^d<2^{520}\), and \(r^a<2^{520}\). Store all odd powers of remaining r under this conservative cap; exhaust all (c,d) with the required parity and size, check the exact 2-valuation and whether the odd part is among those powers. The computation does not need to decide primality of the large r survivors, since all are checked as a superset.

The [full exact CI run 53288426048](https://github.com/mateocebrian2-afk/erdos-850-research/actions/runs/53288426048) succeeded and yielded: 3,339,315 charts; 926,417 after the r sieve; 498,815 after the center sieve; 784,546 candidate odd powers summed over C; 1,172,697 parity-and-size exponent pairs; **zero hits**. The complete certification script verified all 498,815 four-log certificates at scale 10^100. Digest `755973fb7bad646ae70f7af9f9b2f5a638c5d3254ae1e6f10d13f8ef4489f59a`. This certifies C>10000.

## 5. All v≤120, regardless of C

If v≤120, C divides \(2^v-1=(2^{v/2}-1)(2^{v/2}+1)\). Exact trial division of these two integer factors for each even v=4,...,120 discovers 15 possible primes C>10000 with allowed C modulo8. Four of them are inconsistent with r=4 mod5 forcing 4|v. The 11 other primes have log C<22 (even the largest of the original 15 is at most 2147483647). For this expanded range use Matveev constants \(4\cdot10^{12}\) and \(4\cdot10^{14}\log r\). They give \(H<2\cdot10^{27}h^2\) and again \(H<10^{33}\). The exact three-log lattice calls at B=2*10^33, 2*10^19, 8*10^18 and respective scales 10^110, 10^70, 10^69 give H<10^19, then H<4*10^18, then r<10^69. Indeed \(4\cdot10^{14}\cdot264\cdot81<10^{19}\) and \(4\cdot10^{14}\cdot168\cdot48<4\cdot10^{18}\). The same four-log and power enumeration as §4 verifies the 11 extra C, using B=8*10^18. This checks all v for those C, not just v≤120. The [exact small-v CI run 53288768884](https://github.com/mateocebrian2-afk/erdos-850-research/actions/runs/53288768884) succeeded: 5,832 further four-log certificates and zero solutions. Thus v>120, independently of C.

## Scope

The two completed finite runs establish that the remaining chart has C>10000, v>120, gcd(a,v)=1 and v not a power of2. In addition d is odd and f positive even, e odd, with the residue-dependent squareclass of r−1 and the Wieferich split above. Matveev, the earlier rank-six reduction and PR 220's parity descent are explicit inputs. The finite computations are exact independently of the LLL basis-search implementation. Selected new arithmetic/character transfers are separately checked in Lean. No claim of a full solution of odd rank six, even multipliers, higher support ranks, or #850 is made.

## Verification record

- Exact C≤10000 run: 498,815 four-log tests passed; exact v≤120 run: 5,832 further four-log tests passed. No final hits.
- [Lean run 53289024441](https://github.com/mateocebrian2-afk/erdos-850-research/actions/runs/53289024441) passed all 15 named lemmas; standard axioms only, no sorryAx or trustCompiler. The written proofs and published Matveev/Pell inputs are not themselves fully formalized.
- Separate AI-assisted replay of the preceding PR 242 terminal enumeration agreed with its counts and also obtained zero hits when the small-prime sieve was omitted (275,808 distinct candidate powers). This corroborates the terminal scan only, not the preceding lattice cutoffs. The correct printed pinpoint of Theorem 9.4 is p. 989, rather than p. 985 in PR 242. The digests of the lattice runs summarize candidate/scale pairs; certificates are reproducible by the script and not a stored list of lattice witnesses. Independent human review is still pending.
