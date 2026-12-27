# Reviews of proposed arguments

Each entry records what a reviewer checked, how, and what was found. A review by an AI model is not independent human review.

## CENTER_DESCENT, ENDPOINT_SUPPORT and EXTREME_POSITIONS (section 1), 26 December 2026

Reviewer: Claude (Anthropic, Claude Opus 5.5). The notes were written by OpenAI Codex (GPT-6).

**Verdict.** No error affecting a stated result. One arithmetic slip in ENDPOINT_SUPPORT, now corrected; the conclusion was unaffected.

**[CENTER_DESCENT.md](CENTER_DESCENT.md).** Checked line by line:

* $c=N^3/M$ is an integer with $1<c<A$. The case $c=1$ is excluded mod 3.
* $b^3\mid g$, and $h=g^4/c^3=N^3/(Mb^4)$.
* The endpoint reductions give integrality of $k$ and $e$, with the factor 2 for $\gcd(N-1,N+1)$.
* Catalan–Mihăilescu excludes $k=e=2$. $e=1$ gives an integral point of $Y^2=X^3+4$ with $X>0$; LMFDB 108.a2 lists only $(0,\pm2)$.
* The lower height bound uses $a\le A/c^{3/4}$.
* I checked the identities for $d$, $e=2b^3+ad$ and $Ek=(L+2b)^3$ independently with SymPy.
* The bound $E<259/300+8/L$ uses $g^{1/3}>(15/2)^2$, which follows from $g^{1/6}>15/2$. The note's text quotes the weaker $g^{1/3}>56$.
* I recomputed the finite check independently: 5,064 tuples, no solution. The steps to $L>(7/10)\sqrt g$ and the upper height bound follow.
* The identity $d\sqrt h/2=Jz-1/z$ was checked symbolically. The two exclusions hold with the stated margins (for example $-0.49942$ and $0.49976$ at $61/100$ and $41/25$). The lower bounds for $b$ follow from $h<4/q$ and $h<4q$.
* The verifier reproduces its log exactly.

**[ENDPOINT_SUPPORT.md](ENDPOINT_SUPPORT.md).** Checked:

* The identity for $D-4$.
* $p\mid D-4$ for every odd prime of the endpoint quotients, since $\nu_p(e)\ge3\min(r,s)-r>0$ and $N^5/M^3\equiv1\pmod p$.
* The exclusion of $D=4$. At odd primes other than 5 the two terms have valuations $r$ and $2r$. At 2 they have valuations $r+2$ and $2r+2$; the note had $2r+1$, from writing $\nu_2(e)=2r-1$ instead of $2r$. Both values exceed $r+2$, so $D\ne4$ either way.
* The separation $N^2<V<U<N^5$, $0<U/V-1<2/(N-1)$, and $\gcd(U,V)\mid4$.
* The Matveev application with degree one, $B=10X$ and $X<2^{100}$.
* The lattice argument. This covers the norm bound (2), the Gram–Schmidt lower bound from leading minors, the reduction of the bound on $X$, the exact enumeration of the ellipsoid, the proximity and size filters, and the cubic in $M$ with its bisection.
* With python-flint 0.9.0 the primary run (18 s) and the audit (20 s) reproduce both logs exactly. That gives $R>100000$ and the exclusion $1/25001\le q\le25001$.

**[EXTREME_POSITIONS.md](EXTREME_POSITIONS.md), sections 1–3.** Checked:

* The certificate criterion: the height bound $t\le\ell+d+1/1000$, the valuation of $G(N,M)$ from the order inequalities, the loss at 2 of at most $\min(n,m)$, the lower bound for $|G(N,M)|$, the convexity of the interval test, and the final resultant step.
* The deductions in section 2 for the case used by ENDPOINT_SUPPORT. In the concentrated case the rows for H force a fall beyond five at that position, which rules out one endpoint lacking a rise beyond three when no fall exceeds three.
* The verifier checks coverage from $t=1$ through $\ell+d+1/1000$. The primary run (32 s) and the cross-check (26 s) reproduce their logs exactly.

**Not checked.** The smaller-start exclusion through 140 million, which all three notes cite (reviewed in a later entry below). The certificate searches themselves; only their outputs were verified. The other sections and notes in this line.

## SAME_DIRECTION and TWO_SIDED, 26 December 2026

Reviewer: Claude (Anthropic, Claude Opus 5.5). The notes were written by OpenAI Codex (GPT-6). Neither is used by EXTREME_POSITIONS, which is self-contained. SAME_DIRECTION uses the criterion of EXTREME_POSITIONS, section 3, reviewed above.

**Verdict.** No error found.

**[TWO_SIDED.md](TWO_SIDED.md).** Checked:

* The height bound $t<L+d/3$ from $Y_i\le E_{i,L}X_i^L$, which needs no matching.
* The valuation bound (1), including the primes that divide only one side.
* The loss at 2 of at most $\min(n,m)$, also when the endpoint with $r=1$ differs from the one with $s=1$.
* The lower bound $|F(N,M)|\ge2^{-C}N^{3a+3tb-d\max(a,b)}$, and the convexity of the interval test.
* The two single witnesses, and the resultant step. A common zero makes the resultant vanish even when a leading coefficient does.
* The deductions in section 1: the factor $33/8$, the fifth power, and the three conditional statements from the rows $(2,7)$, $(3,5)$ and $(4,4)$.
* In `check_seven.py` I read the resultant routine, which interpolates at $D+1$ points where both leading coefficients survive, with exact Newton differences. I also read the root exclusion and the upward rounding of powers of 2.
* The verifier requires coverage of $[1,L+d]$ in every row. The main run and the cross-check reproduce their logs exactly.

**[SAME_DIRECTION.md](SAME_DIRECTION.md).** Checked:

* Section 2 ($c=N^3/M$, $\operatorname{lcm}(N-1,N+1)\mid(c-1)^3$, $t<7/3+1/81$).
* Every deduction in section 3 from the table:
  * the six placements of $\{H,R,B\}$ through the three rows and their reversals;
  * the coverage of $[1,3.001]$ for each placement, using the rows for R (H is a special case) and section 2 for the endpoint pair;
  * the rows forcing rises beyond 7 and 8;
  * the falls statements through FFB and FBF with the marked thresholds;
  * the statement with $17/5$;
  * the four single-position bounds.
* The sharper losses at 2 for FFX and FXF.
* The verifier's patterns and thresholds match the note, including the marked rows (F and B take the rise threshold $L$, B keeps the fall threshold 3). The main run and the cross-check reproduce their logs exactly.

**Not checked.** As above: the smaller-start exclusion through 140 million, which both notes cite for the application to #850 (reviewed in the next entry), and the searches that produced the certificates.


## Smaller-start exclusion, 16,000,001 to 140,000,000, 26 December 2026

Reviewer: Claude (Anthropic, Claude Opus 5.5). The notes and code are earlier work in this repository, partly prepared with ChatGPT. This is the exclusion that the three entries above cite but did not check. It covers the driver `extend_middle_reconstruct.py`, the five logs `middle_reconstruct_*M.log`, and the cutoff list `quartic_100m.log` that the driver uses.

**Verdict.** No error found. Two of the 124 million-start runs reproduce their logs exactly. The logs cover the interval with no gap. The list of starts with $D(t)\le10^8$ agrees with a direct sieve for every $t\le10^{11}$. Positive controls on genuine points pass every stage.

**Mathematics.** I read each stage in the code and its note, and checked:

* **Prime-power coordinates** ([SMALLER_START_BOUND.md](SMALLER_START_BOUND.md), §1). The Zsigmondy argument, and its exceptions: $(p,b)=(2,3)$ at positions 0 and 1, and at position 2 both $(2,6)$ and the case $b=2$ with $p+1$ a power of 2. The driver skips exactly the starts with a coordinate of fewer than two primes.
* **Parity candidates** (§2–3). Put $d'=DC^2$. Every prime of $Z$ lies in $R=\operatorname{rad}(d')$, so Størmer forces the fundamental solution, and the $w_i$ must be distinct. The Legendre rows, the kernel enumeration, $F_i=\operatorname{sf}(\operatorname{sf}(x+i)w_i)$ and the local tests modulo 32, 5, 7, 13 and 17 are necessary conditions. `candidates` implements them as stated.
* **Partner cutoff.** For a partner $y$, $D(y)=F_0F_1F_2/\gcd(F_0,F_2)^2$. If this is at most the cutoff, $y$ is a listed start, and every listed start is excluded as an anchor in both directions.
* **Exact residue sets** ([SUPPORT_RESIDUE_SIEVE.md](SUPPORT_RESIDUE_SIEVE.md)). The orbit argument gives every residue, including primes that divide the modulus. The residues depend only on $p$ modulo $m$, which the cache uses.
* **Middle reconstruction** ([MIDDLE_RANK_RECONSTRUCTION.md](MIDDLE_RANK_RECONSTRUCTION.md)). I checked each step:
  * The least index. I proved it independently. If $m$ is the least index with $R\mid T_m$, then $k=mj$ with $j$ odd and $T_k=T_j(T_m)$. Here $T_j(X)/X\equiv\pm j\pmod{X^2}$, so every prime of $T_k/T_m$ divides $j$, to at most the same exponent, and $T_k/T_m\le j$. This fails for $j\ge3$.
  * The exponents $e_p=v_p(T_{r_p})+v_p(k/r_p)$ follow from lifting the exponent; at 2 the cofactor is odd.
  * Bennett–Walsh gives $k=\alpha(b)$ for $b>1$, and Cohn gives $k\in\{1,2\}$ for $b=1$.
  * The endpoint index comes from Størmer for $dC^2$, with $C$ the endpoint primes not dividing $d$. It stays valid when a prime of $d$ also divides $U_k$, since Størmer needs only $\operatorname{rad}(Z)\mid\operatorname{rad}(dC^2)$.
  * The canonical classes: at odd index $T_{2m+1}\mp1=(T_1\mp1)(C_m\pm C_{m-1})^2$, and at even index $2dU_m^2$ and $2T_m^2$.
  * The exact reconstruction, and the rank routines `rank_p`, `rank_prime` and `rank_combine`, including $p=2$.
* **Linked sieves** ([LINKED_EXPONENT_SIEVE.md](LINKED_EXPONENT_SIEVE.md), [MULTI_LINKED_SIEVE.md](MULTI_LINKED_SIEVE.md)).
  * Each exponent difference is $z=w+2u$ with $u$ unrestricted. At an odd support prime $q$ of another coordinate, the ratio $(y+i)/(x+i)$ is $\equiv1\pmod q$.
  * `two_log` is a homomorphism onto $\mathbf Z/2^k$, since a nonresidue generates the 2-Sylow subgroup.
  * External primes avoid every support, so the inverses exist.
  * The affine solver and the coset-image routine are exact, as their brute-force self-checks confirm.
  * The simultaneous search rejects only an inconsistent system. A search budget never rejects.

**Computation.** The scripts and their outputs are in [reviews/smaller_start_140m](reviews/smaller_start_140m/README.md).

* I reran 139,000,001–140,000,000 with cutoff $10^8$ (281 s, 2 workers, Python 3.12) and 22,000,001–23,000,000 with cutoff $5\cdot10^6$ (371 s). In both runs all ten block lines and the totals are identical to the logs.
* An audit script checked the five logs. They hold 124 runs covering 16,000,001–140,000,000 with no gap. Every block counts its starts, the totals equal the block sums, and no start is unresolved. No candidate reached the final Pell stage.
* `quartic_anchor_check.py quartic_100m.log` reproduces `quartic_anchor_100m.log` exactly.
* A direct C sieve of $D(t)$ for all $t\le10^{11}$ finds exactly the 3,639 listed starts. It uses no Bennett theorem and no continued fractions. Starts beyond $10^{11}$ rest on Bennett's theorem and the enumeration code. The largest listed start is 76,069,501,248.
* Positive controls:
  * I took every genuine Pell point $t=T_k-1$ with squarefree $d\le3000$ and $T_k<10^{20}$, at every index, factored with SymPy. All 5,051 pass the middle stage and are reconstructed exactly. A misapplied least-index, valuation, Bennett, endpoint or class step would reject one of them.
  * I took 3,000 random anchors in 139–140 million, each with its own pattern (partner $y=x$). All pass the residue, linked and simultaneous sieves.

**Not checked.**

* Starts 1–16,000,000 (`verified.log` and six extension logs) were not rerun.
* Stage 1 of the $10^8$ enumeration (`bennett_enum.cpp`, 33 minutes on 4 cores) was not rerun.
* Bennett's theorem is taken as published.
* Only 2 of the 124 runs were repeated.

## PRIMITIVE_PAIRS, 26 December 2026

Reviewer: Claude (Anthropic, Claude Opus 5.5). The note was written by OpenAI Codex (GPT-6).

**Verdict.** No error found in Theorems A, B and C or in the consequences of section 8.

**Theorem A (sections 2–5).** Checked:

* The two-logarithm input (1). It is Laurent–Mignotte–Nesterenko, Corollary 2, with $D=1$. Choosing $b'$ larger than $b_1/h_2+b_2/h_1$ is allowed because the bound is monotone in $b'$.
* The reduction to $a^jb^\sigma=(A/B)^k$ with $1\le j\le(k-1)/2$. The bounds $1<A/B<a$, $B>n/d$ and $B^k\le(n+d)^jm$, including the case $\sigma=-1$, and the multiplicative independence of $a$ and $A/B$.
* The constants $1.01$ and $1.1j$, the step to $z<56\max(\cdot)^2$, and $k<25000L<n/250$.
* Section 3:
  * The Padé pair is the diagonal $[s/s]$ approximant of $(1+X)^\alpha$. I checked this independently for $\alpha=1/3,2/5,3/7$ and $s\le5$ by solving the linear system.
  * The operator identity $L_\alpha[fQ]=fL_{-\alpha}[Q]$ holds for any $Q$ (SymPy). The recurrence coefficient is $(h+1)(h-2s)$.
  * The Wronskian is $-\alpha c_sX^{2s}$, and $c_s=\prod(1-\alpha^2/i^2)$.
  * The sign and bound (3), which approximate from below.
  * The denominator $D_s$, cleared by a progression of step $k$ that is coprime to $k$.
  * The bounds (4); the factor $2\cdot(9/4)^s\le6^s$ absorbs $2\alpha d<2$.
* Section 4:
  * Only $\sigma=-1$ can coincide, and then $0<U-V\le d\gcd(U,V)$.
  * The four-gcd bound, using $\gcd(u^j,v^k)\le\gcd(u,v)^k$ for $j\le k$, $\gcd(n+d,P)\mid P(-d,d)$ and $\gcd(n,Q)\mid Q(0,d)$.
  * I recomputed all four table rows from my own Padé solution: $l=1,5,2,3$, $h=1,4,7,4$, $w=2,756,162,14000$, $e=1,2,3,4$, with all coefficients of $U-V$ positive.
* Section 5:
  * The choice of $r$ and the bound $B\ge B_r$. The bound $|A/B-f|<1/m$, and (6).
  * The special case $k=3,r=1$. Its bound $<1.35/36+8(1.001)^5/9<1$ holds with margin.
  * $R_k$ increases with $k$. Every base ratio and every step exceeds one: $n/(16\cdot18^2\cdot27^2)$, $n^2/(16\cdot18^6\cdot27^5)$, $n/129600$, $n/5760$, and $(n/8)^{3}/(2\cdot63^2n^2)$ at $k=7$.

**Theorem B (section 6).** Checked:

* The case $k=2$ reduces to Størmer for $(2n+1)^2-1$ or $(n+1)^2-1$.
* A sublattice of $\mathbf Z^2$ that is onto modulo every prime is all of $\mathbf Z^2$.
* For constant ratios, the identity $(su-rv)\log H\log J=\log m\log a-\log n\log b$ and the bound $T>n/5$.
* The second application of (1), with $b'=3T$ and $\log b<4e^{-T}$, and the final comparison $n/5-2>37(\log n)^4$.

**Theorem C (section 7).** Checked:

* Cube classes:
  * The four $\mathbf F_3$ lines and their starts $2(Z-1),2Z,Z-1,2(Z^2-1)$.
  * The list of six possible repeated starts. My own enumeration of all sixteen coincidences gives the same list.
  * The cases: $M$ coprime to $N$; $M=N^2$, where $N^2+1\equiv2\pmod4$.
  * The use of Theorem A without supports.
* Square classes:
  * Every entry has an odd prime, by primitive divisors at $b\ge28$.
  * The Pell parametrisation and the gcd lemma, which uses the reduction to $\mathbf F_{p^2}$ and also covers $p\mid D$. I tested it on 832 cases with $D\le30$ and indices up to 8, with no failure.
  * The shared position; $x+\delta$ is a power of two, and $r=1$ is excluded. This also covers equal solutions, $h=l$.
  * The identity for $W_\ell$, its growth $|W_\ell(z)|\ge3^{(\ell-1)/2}$, and the congruence $W_\ell(z)\equiv\ell\pmod{\ell^2}$, using $24\mid\ell^2-1$.
  * The equations $3^s\pm1=2^t$, the exclusion of $9\mid r$, and $T_3(5)=485$.

**Consequences (section 8).** The identity $F(Z)=Z^3v_Z/u_Z$, so $F(N)F(M)$ is not a cube. The two positions with differing ratios. The rank argument: each position contributes the image of its local rows under a fixed linear map, so local rank at most one everywhere gives total rank at most three. Rank at least three for every prime $k$: each odd prime's valuation vanishes on one of the three bases from Theorem B.

**Computation.** `check_primitive_pairs.py` reproduces its log exactly (2 s). My own checks are in [reviews/primitive_pairs](reviews/primitive_pairs/independent_checks.py), with [output](reviews/primitive_pairs/independent_checks.log).

**Not checked.** The proof of Laurent–Mignotte–Nesterenko, which is taken as published. The hypothesis $N-1\ge2^{27}$ for all matches comes from the smaller-start exclusion, reviewed in the previous entry.

## VALUATION_COUNT, 26 December 2026

Reviewer: Claude (Anthropic, Claude Opus 5.5). The note was written by OpenAI Codex (GPT-6).

**Verdict.** No error found in Theorems 1–4 or in the bound (8) of section 7. Section 8 is a correct modification of [PRIMITIVE_BARRIER.md](PRIMITIVE_BARRIER.md), which has not itself been reviewed.

**Counting facts (section 2).**

* Fixed support gives at most $2^w$ partners. Klazar's Størmer theorem needs $D$ nonsquare. The note does not say so, but it is automatic, since $4m(m+1)$ lies strictly between $(2m)^2$ and $(2m+1)^2$.
* The prescribed-support count: $h!\le T$ gives $h\ll\log X/\log\log X$, and $\binom{J+h}{h}=X^{o(1)}$.
* Removing a group: $x^b/y^a=U/V$ removes exactly the slope $(a,b)$. Reducing modulo a prime of $x+e$ gives (1). The right side is nonzero when $U\ne V$, because its two terms have different absolute values.

**Theorem 1 (section 3).**

* Many primes. The bound by $z^{-W}\sum(2z)^{\omega}$ is valid. The averaging step uses AM–GM, which the note calls Cauchy–Schwarz. The divisor-sum bound is correct, and so is $\sum_{p\le U}1/p\le e\log(1+\log U)$ via $\log\zeta(1+1/\log U)$. With $W\asymp(L/H)^{1/3}$ the bound (2) follows.
* Matveev. It is applied to $\prod p^{\nu_p(m+1)-\nu_p(m)}-1=1/m$ with $D=1$, nonzero exponents and $A_i=\log p$. This gives $T\le E=\exp(C_1WH)$ with $C_1$ absolute.
* Removing one prime:
  * The smooth case contributes $X^{1/2+o(1)}$.
  * The congruence (3), $C^s+(-1)^sB\equiv0$ modulo each prime of $n+1$, holds. The case $K=0$ forces $m=n^s$ with $s$ odd, and Zsigmondy at exponent $2s$ leaves only $(2,8)$.
  * When $K\ne0$, the count $(X/P)(1+E)^{W+1}(1+O(EL^2))^W$ is correct, and $C_2\eta^3<1/4$ closes the argument.

**Weighted estimate (sections 4–5).**

* Inequality (6) holds prime by prime. A prime on the ray $j(a,b)$ has excess at most $w_p$ times the summand of (4) at $(a,b)$.
* The bound $\prod g_i\le|m-n|\prod(j-i)$ follows by pairing with a maximum.
* The encoding by $\operatorname{rad}(UV)\le X^{R_i-L_i}$ is sound.
* The case $U=V$. Primitive divisors at exponent $2t$ (right neighbour) or $t$ (left neighbour) exclude it, except for $H=2$ and the family $t=2$, $H+1=2^j$, which costs $O(\log X)$ choices of $H$.
* The weight families are correct. For $J=4(k-1)$ the sum is exactly 1 and the exponent is $1/k-1/(8k(k-1))$, which I checked for $k<30$. For general $A$ with $5\le J<40$ the sum is also exactly 1.
* My own sums over $a,b<300$ reproduce all ten table rows.
* The formal limit distribution has total mass $1/k$, gcd weight $1/k$, heights 1 and largest group mass $l$.

**Theorem 4 (section 6).**

* The three inequalities on $\theta$. The cubic $3j^3/8+cj^2+15j/2+2$, with $c=13/4$ or 3, agrees with a symbolic computation for each parity. I also checked the three inequalities exactly for $2\le k\le2000$.
* The first reductions, including slopes with a coordinate above $3/\varepsilon$. The slope bound $R-kE$.
* The selection count (7). It uses the prescribed-support count for the exponents at each position, and the lcm bound.
* The crossing case:
  * $w\le(R-kE)/2$, by comparison with a predecessor position.
  * The claim $(h+1)c\le z+B-w$. Only $r=h$ contributes, split by $s=1$ and $s\ge2$; the saving of $w$ covers both possibilities for the last exponent.
  * The final cost bound is $\le E$ exactly when $E\ge\theta$.
* The non-crossing case, with $C=(h-1)(h-2)/2$ and $1+C-(h-2)\ge0$.
* The refinement at $k=3$. Every inequality used is an equality at $E=5/19$ and strict above it. Also $B<E$ and $8w\ge1-E$ gives excess at least $1-E$.

**Sections 7–8.**

* The bound (8):
  * $a+tg_1$ divides a power of $ab+t$.
  * The divisibility $D^2S_0S_1\mid n(n+1)$, case by case.
  * $U\ne V$ since $n<m$.
  * The choice $Z=\sqrt{X/T}$.
* The abc remark uses $\operatorname{rad}(n(n+1))\le g_0g_1$ and is labelled conditional.
* In section 8:
  * The image dimension $\ge2$ leaves room for nonconstant vectors.
  * Fixing a third exponent to 0 modulo each selected prime before the lift is compatible with it.
  * The last CRT step makes the vector nonconstant at every prime outside the period.
  * The rows $(1,1+e_p)$ then give rank four.
* The citation of Lebowitz-Lockard (Theorems 6 and 9: $x^{1/k+o(1)}$; Section 4 has a different hypothesis) is accurate.

**Computation.**

* `check_valuation_count.py` reproduces its log exactly.
* My own search finds all length-two matches with both members at most $3\cdot10^6$: the family $2^j-2$ for $j\le10$, and $(75,1215)$. On these ten pairs, in both orders where it applies, the divisibilities (1), (3) and $D^2S_0S_1\mid n(n+1)$ all hold. $K=0$ occurs only at $(2,8)$.
* Scripts and outputs are in [reviews/valuation_count](reviews/valuation_count/independent_checks.py).

**Not checked.** The proofs of Matveev's, Størmer's and Zsigmondy's theorems, which are taken as published. PRIMITIVE_BARRIER.md, which section 8 modifies.

## COMMON_GAP and GAP_COUNT, 26 December 2026

Reviewer: Claude (Anthropic, Claude Opus 5.5). Both notes were written by OpenAI Codex (GPT-6) and arrived in PR #89.

**Verdict.** No error found. Every step of both notes was checked, and none needed correction.

**COMMON_GAP, section 1.**

* The integrality of $t$.
* The identities $F=b_i/\gcd(g_i,b_i)$, $H=a_iQ$, $Q^2\ge H$ and (4).
* (5) holds because $\gcd(X,Y^2)\mid\gcd(X,Y)^2$.
* The congruence $g_{i+d}\mid d(H+dF)$ and every zero case: $y=x^2$ with neighbour $+1$; with neighbours $-1,-2$ (powers of two 1 and 4); and $2y=x^2$.
* The bound (6) for each of the three placements.
* The constants: $(x-1)(x-2)\ge0.72x^2$, $288^2<(16\cdot0.72)^5$ and $(0.72/324)^2>16^{-5}$.
* (3), using $Q\ge2$ and $(x-H)^2<(x-1)(x-2)$.
* The bound $X_l\le g_l^K$ under a fall bound $K$.
* (7).
* The $17/7$ consequence, using $Q^2\ge2H$ in both cases $a_i>1$ and $a_i=1$.
* The $5/2$ consequence, using $H\le Q^{8/5}$.
* The 2-adic argument that two even endpoints cannot both rise beyond two.

**COMMON_GAP, sections 2–3.**

* The formulas (8).
* The primes of $R_\mp$ divide $t+1$, and the two supports are disjoint.
* Theorem B forces $\gcd(a,b)=1$. Here $R_+/R_-$ is $a^{-1}b$ in the notation of Theorem B, with $(u,v)=(-1,1)$.
* The order argument in $(\mathbf Z/t)^\times$.
* $M=N^3,N^5$ is impossible because the cofactors reduce to $h$.
* The odd-power description of the solutions of $X^2-(q^2+1)Z^2=-1$.
* In 3.1:
  * the even-exponent claim;
  * the reduction to $s-e=el$ with $l$ odd, including the residue analysis modulo $w^e+1$;
  * the valuation $\nu_p(X/q)=\nu_p(m)$, using $\nu_p(2j+1)<2j$;
  * the conclusion $M=N^5$.
* In 3.2:
  * the Zsigmondy step and both exceptions;
  * $s=e$ gives $M=N^2$;
  * the case $s<e$;
  * the contradiction $Z\equiv1$ modulo every prime of $q$.

**GAP_COUNT.**

* Section 1: the identity $2b_0a_1a_2=2U+tm_1m_2$, that every prime of $b_0$ divides $2(U+t)$, and that $m$ is recovered by monotonicity.
* Section 2:
  * the bound $t\operatorname{rad}(U)\le2X^{1-G+L}$;
  * the selection cost $\max(c',1-z')$ on the larger side and $\max(c',v-z')$ on the smaller;
  * the bounds $W_h\le B$, (1), and the position excess $A-x_i$.
* Section 3:
  * the large threshold $\alpha$, with $12\alpha>A$ and $B<E$;
  * the grouping;
  * the bound $A/5$ for an unequal pair;
  * every subcase, including $w>7/40$, $R_k<13/40$, the excess $>7/20$ from degrees at least three, and a shortfall below $\min(E-w,1/20)$.
* Section 4:
  * the three lines of (2);
  * heavy fourth powers have $s=1$;
  * the bound $Z_{\rm out}-9b\ge\dots$ and both closing inequalities: $35E>26/3$ for two or more heavy occurrences, and $42E>31/3$ for one;
  * in 4.2: $Z'=3v-R$, $2Z'/3\ge v-E$, $y\le q<B/3$, the bound $w\le\min(E/2,E-2y)$, and all three partition cases, including at least five merged groups.
* The upper limit $E<13/50$ is never needed; every inequality used improves as $E$ grows. This is harmless, since only $E\downarrow1/4$ matters.

**Computation.**

* `check_common_gap.py` reproduces its log exactly.
* My own checks are in [reviews/common_gap](reviews/common_gap/common_gap_checks.py):
  * the bounds (1)–(3) and (4)–(6) at 180,000 random positions, with $N<10^5$ and $M$ up to $N^3$, for arbitrary pairs as well as matches;
  * the Pell facts for $q\le300$ and odd $m<40$;
  * the ratio congruences.
* I stress-tested the selection argument of GAP_COUNT on weight configurations that satisfy every constraint it uses: heights, $G\le1$, $1-G+L>E$, $R_i>E$ and the slope bounds. The best selection on each side is found exactly by meet-in-the-middle.
  * Among 2,033 feasible extreme points at $E=0.2501,0.255,0.2599$, every one has a selection.
  * An adversarial cutting-plane search at $E=0.2505$ ran 721 linear programs over 238 structures and found none without a selection. The smallest margin it reached was $0.17$.
  * This tests the argument without proving it.

**Not checked.** Theorem B of PRIMITIVE_PAIRS (reviewed above) and Zsigmondy's theorem are used as stated. The limit argument for the $o(1)$ tolerances in GAP_COUNT section 2 is informal, but standard.

## THREE_RISES and RISE_PRODUCT, 27 December 2026

Reviewer: Claude (Anthropic, Claude Opus 5.5). Both notes were written by OpenAI Codex (GPT-6) and arrived in PR #90.

**Verdict.** No error found. Two remarks on dependencies, neither affecting a stated result:

* The fixed-set estimate (2) of RISE_PRODUCT uses Sections 2–3 of MULTIPLICITY_INTEGRAL.md from PR #79. That PR was merged into the branch `research/central-h`, not into main, so the note is not in this tree. I read those two sections at the pinned commit (below).
* The two examples after (2) in RISE_PRODUCT Section 1 also rely on (2), and so on PR #79: the exponent $(3-\sqrt5)/2$ and finiteness for $K=5/2$, $L<18/5$. They follow the paragraph on the elementary route, which gives less. At $K=5/2$ with $D_K=1$, the elementary bound is $F_{2,\mathrm{out}}\ge M^{8/27-o(1)}$, and confinement is excluded only for $L<54/23$.

**[THREE_RISES.md](THREE_RISES.md).** Checked:

* Section 1:
  * $D=\prod_jX_j^2/\gcd(X_j^2,Y_j^5)=D_{5/2}^2$.
  * Under $D=1$ we have $\sigma=1$, so (1) gives $E_i>1$, which is the table.
  * The required primes are distinct: a prime with $4s>11r$ has $s\ge3$, and one upper even endpoint has valuation one.
* Section 2:
  * The dichotomy: either some endpoint has $r=s=1$ at 2, or the high endpoint changes sides, and then the centres are $3$ and $1\bmod4$.
  * Reciprocity, $(2/W)^a(-1/H)=(e/W)$, including that each endpoint is $e$ modulo every prime of $W$ and $W\equiv1$ modulo every prime of $H$.
  * The two tests at $U-1$ and $V+1$, and the table modulo 8. Only $(7,1)$ survives, so both high endpoints are divisible by 8, the old one has $r\ge3,s=1$, and $2\mid D$.
* Section 3:
  * $T\le L+1/10000$ from $E_i\ge y/x^L$.
  * The correspondence between Taylor points and positions for all three choices, including the evaluation at $(-x,-y)$ for the left endpoint.
  * The local bound at the chosen position: on the cone spanned by $(5,2)$ and $(1,L)$, $cr+ds\ge ur+vs$. Below it the bound equals $ns/2$, above it $mr$, and in all three ranges it is nonnegative.
  * The bound at the other positions.
  * The 2-adic overlap in all three cases, with extra loss at most $n/2-n/5=3n/10$, paid by $\sigma^{3n/10}$.
  * The passage to (2): $u/2\le n/10$, $v\le n/2$, and $((x-2)/x)^{2n/5}\ge2^{-(A+C)/1000}$ from $A+C\ge2n/5$ and $x\ge2^{27}$.
* Section 4:
  * The size test, with linearity of $\delta_{cd}$ and convexity in $T$.
  * The removable factors, which are nonzero at the centre: $Z^4-2ZW+W^2=Z^2(Z^2-1)+(Z-W)^2$, and $M=N^3$ is impossible.
  * A common zero makes the resultant vanish even where both leading coefficients vanish.
* Section 5:
  * The weight argument $W\mapsto hW$, and the degree and multiplicity bounds that follow, for any slope.
  * Translation in the eliminated variable does not change the resultant.
* In `check_rises.py` I read every function:
  * the Taylor conditions at all three points;
  * the vertex $(u,v)$ and the constants $A,C,H$;
  * contiguous coverage from $T=1$ to $3.0001$ at the centre and $3$ at the endpoints;
  * the upward rounding of powers of 2, where raising an exponent to a floor only enlarges the bound;
  * the restriction of factor removal to the centre;
  * interpolation at points where both leading coefficients survive, with exact Newton differences;
  * the residue test and the integer-root test.
* `audit_rises.py` differs as the note says; its gcd step also requires the whole common factor to be a product of the listed centre factors.

**[RISE_PRODUCT.md](RISE_PRODUCT.md).** Checked:

* Section 2:
  * Integrality of $t$, pairwise coprimality of the $u_i$, and $G=CUv$, $AG=N^3-N$.
  * The identity $2b_i\prod_{l\ne i}a_l=2A+t\prod_{l\ne i}X_l$, and the residues 2, 2 and $-1$ that give (3).
  * $2A=t$ forces $M=N^3$, which needs 3 at both endpoints.
  * (4) from $lN=(2A-t)H$ and $N^2\equiv1\bmod U$.
  * Nonvanishing: $2A=t(1-3N)$ is negative, and $3N+1\mid27(N^3-N)\equiv8$.
* Section 3:
  * $Y_i/\gcd(Y_i,X_i^2)=b_i/u_i$, hence $F_2=(M^3-M)C/G^2>MCt^2/4$, and $A\le D_KC^{K-1}$.
  * All three cases of $M^4\le36864D_K^8J^{m_K}$. In the first, the note's $v\le2t$ could be $v\le t$.
  * $N\le3Ct^3$ for $N\ge3$, $N^3\le3AM/t$ when $A>t$, $M<N^2$ when $A>tN$, and $4\cdot36864^{1/6}<24$. The specialisations at $K=5/2$ and $K=3$.
* Section 4:
  * The two interval integrals.
  * The tangent bound, the maximum $1/(4\lambda)$, and $z(1-\lambda)+(L-z)/(4\lambda)=0$ from $w^2=KL$.
  * The resulting full-product exponent $(5-\sqrt{KL})/2$.
  * The cases of unbounded $h$ and bounded $N$.
  * The inequality $(s-2r)_+\le(1-2/L)s+(2/L)(s-Lr)_+$ for $L\ge2$, and the exponent $2-L+2L/m_K$.
* [Bugeaud, Evertse and Győry, Theorem 2.1(i)](https://arxiv.org/pdf/1708.08290#page=3), checked against the paper. For $f$ without multiple zeros of degree $n\ge2$ it gives $[f(x)]_S\ll|f(x)|^{1/n+\varepsilon}$, so $[M^3-M]_S\le M^{1+o(1)}$.
* [MULTIPLICITY_INTEGRAL.md, Sections 2–3](https://github.com/mateocebrian2-afk/erdos-850-research/blob/2000619095d720fee555fbf1c7c79116b02a1f07/MULTIPLICITY_INTEGRAL.md), as used here:
  * The curve lemma: the $S$-integrality of the six quotients, the reduction to a geometrically irreducible component, and the count of $2m+2$ points in four fibres by Riemann–Hurwitz against a pole degree of at most $2m-1$, including the common pole when $n=m$.
  * The fixed-partition inequality (2): the two polygon facts, the counts of unknowns and equations, the valuation bound at each position, the 2-adic loss, and the summation by parts.
  * With the partition $\{0,1/K,L\}$, (2) is exactly the two-interval inequality used.

**Computation.**

* With python-flint 0.9.0 and SymPy 1.14.0:
  * `check_rise_product.py` reproduces its log exactly (2 s);
  * `check_rises.py` (53 s) and `audit_rises.py` (55 s) reproduce theirs exactly.
* [reviews/three_rises/independent_rises.py](reviews/three_rises/independent_rises.py) shares no code with either verifier. It reads only the two certificate files.
  * Taylor expansions use synthetic division, one variable at a time.
  * The size test uses 256-bit interval arithmetic.
  * Each pair is decided by the full bivariate resultant, computed directly, so neither the degree bound nor the multiplicity bounds are needed. Integer roots come from factoring over $\mathbf Z$.
  * All 41 rows pass, and every one of the 39 resultants is nonzero, with integer roots only in $\{-1,0,1\}$ or $\{0,1,2\}$.
  * The largest size sums are 0.97817 at the centre and 0.99790 at the endpoints, matching the primary log.
  * As an empirical check of Section 5, the true degree and vanishing orders respect the bounds used for interpolation in every pair. [Log](reviews/three_rises/independent_rises.log) (about 5 minutes).
* [reviews/three_rises/rise_product_checks.py](reviews/three_rises/rise_product_checks.py) uses valuations from factorisation rather than gcd identities. It checks:
  * the normalisation identity, (3)–(5), all three cases and (1) for $K\in\{1,2,5/2,3,7/2,10\}$ at 5,000 pairs with $N<10^6$, covering every case;
  * the 57 cubic centres $M=N^3$, $N<60$;
  * the Section 4 identities and the quoted constants. [Log](reviews/three_rises/rise_product_checks.log).

**Not checked.**

* The smaller-start exclusion through 140 million, which THREE_RISES cites (its 16–140 million part is reviewed above).
* Siegel's theorem, the Riemann–Hurwitz formula and the theorem of Bugeaud, Evertse and Győry, which are used as stated.
* Sections 4–7 of MULTIPLICITY_INTEGRAL.md, which are not used.
* The certificate searches themselves; only their outputs were verified.

ENDPOINT_LIFT (PR #92) and BOTH_ENDPOINTS (PR #93) build on THREE_RISES and remain unreviewed.
