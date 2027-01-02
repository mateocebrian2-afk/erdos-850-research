# A simultaneous obstruction with unbounded numbers of factors

Let $U=2^{24}+1$, $E_0=2U+1=33554435$, $m=97\cdot6533$ and $6533=47\cdot139$. Write $\omega$ for the number of distinct prime factors. Use the [notation of Stage 117](README_ETAPA117.md).

**Claim.** For every $j\ge2,\ k\ge1,\ n\ge2$ there are infinitely many reduced steps $u/v$ with

$$
 \omega(D)=j,\qquad \omega(v)=k,\qquad \omega(E)=n,\qquad \omega(u)\ge n+2
$$

for which the simultaneous test below excludes a match, although the two separate projected tests pass to arbitrary precision. This is a construction of particular steps. It gives no assertion about every step of those factor counts.

The exclusion and the lifting criterion are verified in Lean. The selection of primes and infinitude argument are ordinary mathematics outside Lean.

## A sufficient criterion checked in Lean

Suppose $u\equiv U,\ v\equiv1\bmod 6533$. Each prime of $vD$ must be a power of 2 modulo 6533. For each prime $\ell\mid E$ suppose there are integers $s,g$ with $s\mid u,\ v\equiv1\bmod s$ such that

* $g^i\equiv1\bmod s$ implies $3\mid i$.
* For every prime $p\mid v$ and every prime $p\mid E$ other than $\ell$, one can choose an integer $a\ge0$ with $p\equiv E_0^a\bmod 6533$ and $p\equiv g^a\bmod s$.

These conditions define [coverLock117](SupportLock117.lean). They suffice to rule out any layer at a positive multiple of $6533P$. In particular, they rule out a match for the reduced step.

Indeed, take supported representatives of the reduced targets and multiply each by $c_i=\gcd(Z_i,v)$ to represent $Z_i$. The center is a power of 2 modulo 6533. At either endpoint the representative before multiplication omits some prime $\ell$ of $E$, since the opposite endpoint has a nontrivial target gcd and these gcds are disjoint. The primes of $c_i$ are covered separately by the condition on $v$. Add exponents for the two congruences using the same $s,g$ throughout this row. The resulting product equals $1\bmod s$, since $s\mid u$. Its exponent is therefore divisible by three. Thus, for each endpoint, writing $a$ for its value and $b$ for the central value modulo 6533,

$$
 a=(E_0^3)^h,\qquad b=2^k,\qquad (a-b-U)^2=U(b+U-1).
$$

The last equality follows from the quadratic rows. The two powers have periods dividing 23 and 138. [TableLock117](TableLock117.lean) checks all $23\cdot138=3174$ pairs by kernel reduction. Only $(h,k)=(0,0)$ in this range works. Both endpoint comparisons give $Z_0=Z_1=Z_2=1$ modulo 6533, contrary to $Z_0+Z_2-2Z_1=2u$. See [RejectLock117](RejectLock117.lean) and [MainLock117](MainLock117.lean). No exponent restriction on the central power of 2 was needed.

## Realizing all factor counts

Choose distinct primes $s_1,\dots,s_n$ congruent to 1 modulo 3 outside $6m$, with primitive cube roots $g_l$ modulo $s_l$. Set

$$
 S=\prod_l s_l,\qquad L=72m^2S^2,\qquad (a_1,\dots,a_n)=(2,0,\dots,0,-1).
$$

We prescribe $n$ primes $P_i$ for $E$, the last of which will vary. Modulo $m^2$ require $P_i\equiv E_0^{a_i}$, with a negative exponent interpreted by inversion. At $s_l$ require

$$
 P_i\equiv g_l^{a_i-[i=l]}\pmod{s_l}.
$$

Their product is 1 modulo every $s_l$, because $\sum_i a_i=1$. If $P_l$ is omitted, the remaining primes satisfy the criterion with $s=s_l,g=g_l$. Negative exponents can be replaced by nonnegative ones by adding 138. This works since $E_0^{138}\equiv1\bmod6533$ and $3\mid138$.

Take the first $n-1$ primes to be 1 modulo 72. Choose the last residue to be 3 modulo 8 and 7 modulo 9. Also prescribe $d_0$ to be 1 modulo $8m^2$, 2 modulo 9, and $-2^{-24}$ modulo each $s_l$. For the three bases $P_1,P_n,2^{24}d_0$, lift the prescribed classes modulo each $s_l$ to classes modulo $s_l^2$ so that the 2208th power differs from 1 modulo $s_l^2$. All three powers equal 1 modulo $s_l$ and exactly one lift is forbidden for each base, since $s_l\nmid2208$. All choices concern distinct variables. Choose arbitrary unit lifts for the other primes.

The Chinese remainder theorem and Dirichlet's theorem give distinct $P_1,\ldots,P_{n-1}$ with these residues. Put $B=\prod_{i<n}P_i$. Take squarefree coprime integers $F,H$ with respectively $j-2,k-1$ prime factors, disjoint from $B$, each prime 1 modulo $L$. Empty products are allowed. Set $W=LH^2$. In addition to the classes just chosen for $d_0$ and $r_0$ (the last prime's class), impose

$$
 d_0\equiv1,\qquad Br_0\equiv2^{25}Fd_0+3H\pmod{H^2}.
$$

This is consistent because $H$ is coprime to $BL$. Define three affine forms in integers $a,b$ by

$$
 d=d_0+Wb,\qquad r=r_0+Wa,\qquad t=\frac{Br-2^{25}Fd}{3H}.
$$

The coefficients are integral. At 3 the numerator is $7-2\cdot2=3\bmod9$, giving $t\equiv1\bmod3$. At 2 we have $t\equiv1\bmod8$. Modulo $m^2$ the numerator is $E_0-2^{25}=3$, and modulo each $s_l$ it is $1-2(-1)=3$. Hence $t\equiv1\bmod m^2S$. Also $t\equiv1\bmod H$. The residues of $r,d$ are units at each prime dividing $W$, including those dividing $H$.

At any other prime $q\ge5$ all three linear parts are nonzero modulo $q$, since $\gcd(B,F)=1$. The excluded pairs occupy at most $3q<q^2$ points. The forms are pairwise nonparallel over the rationals. A fixed positive rectangle with $a/b$ sufficiently large and avoiding the lines where two linear parts agree has all three linear parts positive and pairwise distinct. On its large dilates the unconditional complexity-one case of [Green and Tao, Linear equations in primes, Corollary 1.7](https://arxiv.org/pdf/math/0606088#page=10) gives infinitely many triples of distinct primes avoiding the fixed factors.

Now put

$$
 P_n=r,\qquad E=Br,\qquad D=2^{24}Fd,\qquad v=Ht,\qquad u=v+D .
$$

Then $2u+v=E$, $\gcd(u,v)=1$, and the prescribed counts follow. Moreover $3\cdot97S\mid u$ and $u\equiv Fd\equiv1\bmod8$. The primes of $v$ and odd primes of $D$ are all 1 modulo $m^2$. The primes of $v$ are also 1 modulo $S$. This proves all hypotheses of the exclusion criterion.

## Which separate tests still pass

For **each** $p=47,139$ put $M=97pS$. The three bases are $P_1,D,P_n$. For the initial values the following exponents reproduce the reduced targets modulo $M$.

| $p$ | $z\bmod 97p$ | Exponents in row order |
|---|---|---|
| 47 | 0 | 288, 92, 2208 |
| 139 | 47 | 1248, 4, 1824 |

Indeed every divisor of $v$ equals 1 modulo $M$. The powers at $S$ are 1 since both endpoint exponents are multiples of 3 and the center exponent is even. Each base raised to 2208 equals 1 modulo each prime of $M$ but differs from 1 modulo its square. At $S$ this follows from the lift choices and $F\equiv1\bmod S^2$. At $97p$ the relevant residues modulo $m^2$ are $279896574222,16777216,110881854592$, checked in [MixLock117](MixLock117.lean). The elementary principal-unit lifting lemma and CRT give full coverage of units congruent to 1 modulo $M$ by powers of each 2208th power. The increments at distinct primes use coprime prime-power periods.

[ProjectLock117](ProjectLock117.lean) therefore yields, for every $h$ and every lower bound on the exponents, a simultaneous representation of the three targets modulo $M^h$ by sufficiently large powers of the three bases. One can also impose $vP_1\mid z$, $D\mid z+1$, $P_n\mid z+2$ at the start by CRT, because the bases are pairwise coprime and prime to $v$ and $97p$. The same $z$ works for all $h$ at the chosen $p$.

These are projections at $97pS$. Other primes of the full internal modulus and its zero-pattern tests are not included. The separate **full** layers at all depths have only been established here by reference to the original [Stage 116 example](../stage116/MainPair116.lean), which uses different bases.

## A certified example with three primes at each base

[ExampleLock117](ExampleLock117.lean) proves the exclusion for the following step, using Lucas certificates and direct verification of the congruence criterion.

$$
\begin{aligned}
 u&=161338459158897076289943674088965927683607787942321440767665,\\
 v&=161338459127560673855637127640319328369863982514457453870769 .
\end{aligned}
$$

Here $S=7\cdot13\cdot19$, with cube roots $2,3,7$ respectively. The three primes of $E$ in order are $48968172505094761$, $2333765303940288938833$ and $4235338092786995479723$. Those of $D$ are $2,864353247199058045521,2160916432822031100761$. The denominator is prime. [check117.py](check117.py) independently verifies the certificates and constructs both separate projections up to the tenth power, using one residue per projection at all ten depths.
