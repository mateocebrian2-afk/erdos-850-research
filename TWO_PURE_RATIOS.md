# Two prime-power ratios with an unrestricted third ratio

24 December 2026 · Erdős #850 · Mateo Cebrián Fraile · Proposed result for review

For positive starts $x<y$ with matching prime sets at each offset, write $X_i=x+i$, $Y_i=y+i$, $R_i=Y_i/X_i$ for $0\le i\le2$. Consider two positions with
$$
 R_i=p^a,\qquad R_j=q^b,\qquad p<q\text{ primes},\quad a,b\ge1.
$$

**Computer-assisted result.** For $x>140000000$ both of the following ranges are excluded, with no bound on $y$ or on the prime factors, exponents or denominator of the third ratio.

* $p,q\le10000$.
* $p=2$ and $q\le1000000$.

For the all-height statement we use the project's [previous smaller-start computation](https://github.com/mateocebrian2-afk/erdos-850-research/blob/b9e5764378070b3970ca4d164e9575e2640fd084/README.md) through 140 million. That separate computer-assisted input has not been rerun here. See [the initial method](SMALLER_START_BOUND.md), [extension code](extend_middle_reconstruct.py), and the [50–88M](middle_reconstruct_50_88M.log), [88–100M](middle_reconstruct_88_100M.log) and [100–140M](middle_reconstruct_100_140M.log) logs.

**Application to [PR 38](https://github.com/mateocebrian2-afk/erdos-850-research/blob/221e4807f72a8d954b7e481b30084fd2ac86ecf0/THREE_CHANGES.md).** If exactly three primes change exponent, each ratio needs an increase and only 2 can change at two offsets. Either the ratios are three pure powers and the second largest changing prime exceeds 10000, or, up to reflection, the ratios are $2^a,q^b,r^c/2^d$ and the center prime $q$ exceeds one million. In the pure case containing 2 both odd primes exceed one million. These statements complement the earlier bound on the largest prime. They leave the general case open.

**Analytic result.** For fixed $p$ and $q\le B$, the number of such matches is
$$
 O_p\big((\log B)^3(\log\log B)^4\big).
$$
They can be listed deterministically in time polynomial in the bit length of $B$. Section 2 is independent of every computation and uses no abc input. Its constants are impractical.

## 1. Two comparisons and an integer

Let $h=|j-i|$, $X=\min(X_i,X_j)$, $Y=X+y-x$, $U=Y/X$, $V=(Y+h)/(X+h)$, $\delta=\log(U/V)=|a\log p-b\log q|$. Thus $U>V$ and
$$
 0<\delta< h/X,\qquad X=h\frac{V-1}{U-V}.
$$
Put $H=\log(y+2)$, $L=\log(x+2)$. With
$$
 C=1.44\cdot10^{11}\log p\log q,\qquad F=C(1+\log(3H))
$$
we have
$$
 L<\log 6+F,\qquad H<\log 6+LF,\qquad H<4F^2. \tag{1}
$$
Indeed $0<1-V/U<6/(x+2)$ and $0<(V/U)(X+h)/X-1=h/Y\le6/(y+2)$. Apply [Matveev's estimate in degree one, Luca and Oyono, Theorem 2](https://math.colgate.edu/~integers/n33/n33.pdf#page=3) to the two products. The exponents are below $3H$, the extra rational factor has logarithmic height at most $L$, and $1.4\cdot30^6\cdot3^{4.5}<1.44\cdot10^{11}$. This specializes [the two comparisons of PR 34](CHANGING_PRIMES.md).

## 2. Finding the second base without scanning primes

For fixed $p$, (1) gives $H\ll_p (\log q)^2(1+\log\log q)^2$ by monotonicity of $\sqrt H/(1+\log(3H))$ for large $H$. For example one can take $H<(12C\log(12eC))^2$ as in PR 34. Hence with $q\le B$, $B\ge3$,
$$
 a\ll_p (\log B)^2(1+\log\log B)^2,\qquad
 b\ll_p \log B(1+\log\log B)^2.
$$
The second bound uses $b\log q<H$ **before** replacing $q$ by $B$.

For each exponent pair, $q\mid X_j$ by support equality, and $X_i\ge2$ since an entry 1 would force identical starts. Consequently
$$
 |p^{a/b}-q|\le q\left|\frac{p^a}{q^b}-1\right|
 =\frac{qh(y-x)}{X_iY_j}<\frac{2X_j}{X_i}\le4.
$$
Here $|t^{1/b}-1|\le|t-1|$ for $t>0$. Thus only a constant number of integers near the integer $b$-th root of $p^a$ need testing. Each choice of positions and ratios determines at most one start pair by Section 1. Multiplying the exponent bounds proves the count.

For the algorithm take crude upward integer bounds using bit lengths in the explicit bound for $H$ (even a common polynomial upper bound for both exponents suffices). Integer roots by binary search, [deterministic primality testing](https://annals.math.princeton.edu/2004/160-2/p12), and the rational reconstruction all operate on polynomially many bits. Check the three support equalities by repeatedly dividing each entry by its gcd with the other until reaching 1 or a coprime remainder, in both directions. Each nontrivial division at least halves the integer. No factorization oracle is needed.

## 3. Bounding the finite computation

We now take $x>N=140000000$ and $p,q\le10^6$. Let $d=\operatorname{ord}_q(p)$, $e=\operatorname{ord}_p(q)$, with order 1 modulo 2. Since $q$ divides $D=y-x$ and $X_j$ but not $X_i$, $d\mid a$. Similarly $e\mid b$ (at 2 this is automatic). We discard $\gcd(d,e)>1$ by [pairwise coprimality of degrees](THUE_RANK.md), which uses Størmer for squares and Bennett, Pink and Rábai for odd primes including their exceptional cases. All remaining multiples are allowed.

Both programs use integers $P,Q$ within 1 of $T\log p,T\log q$. Write $z=|aP-bQ|$. Each program verifies the following two implications on the full lattice of positive multiples of $d,e$ for each retained pair.

| $a,b\le$ | Certified $z>$ | Hence $\delta>$ |
|---:|---:|---:|
| $2^{120}$ | $T/2^{160}+2^{121}$ | $2^{-160}$ |
| $2^{60}$ | $T/2^{80}+2^{61}$ | $2^{-80}$ |

* First $H<2^{119}$ by (1), since $C<1.44\cdot10^{11}\cdot14^2$ and the right side $4F^2$ is smaller than $H$ at that threshold, with decreasing ratio thereafter. Thus $a,b<2^{120}$.
* The first gap gives $x<2^{161}$, hence $L<113$. In $H<\log6+LF$ substitute $H=2^{59}$ on the right to get less than $2^{59}$. Again the ratio decreases, so $H<2^{59}$ and $a,b<2^{60}$.
* The second gap gives $L<58$ and now $1+\log(3H)<44$. Thus $H<2+3.67488\cdot10^{14}\log p\log q$. It suffices to search
$$
 a\le A=\lfloor 368000000000000(Q+1)/T\rfloor+10,\quad
 b\le B'=\lfloor 368000000000000(P+1)/T\rfloor+10,\quad
 z\le W=\lfloor2T/N\rfloor+2^{64}. \tag{2}
$$

The width follows from $\delta<2/N$ and the rounding error. These steps do not assume any upper bound on the third prime.

## 4. Testing integrality with a small remainder

All points of (2) in the reported runs have both exponents at least 200. For a match,
$$
 \frac{4X}{h}+2=\frac4{\exp(\delta)-1}+2-
 \frac4{V(\exp(\delta)-1)}\in\mathbb Z.
$$
The last fraction is below $2^{-118}$ by $V\ge2^{200}$ and $\delta>2^{-80}$. For $0<\delta<2^{-26}$,
$$
 \left|\frac4{\exp(\delta)-1}+2-\frac4\delta-\frac\delta3\right|<\delta^3.
$$
Indeed for $t=\delta/2$, subtract $(1+t^2/3)\sinh(t)/t$ from $\cosh(t)$. The terms of degrees 0 and 2 cancel and the absolute tail is less than $4t^4$ by the series. Divide by $\sinh(t)/t\ge1$ and multiply by $4/\delta$.

Set $v=z/T$. Since $T\ge2^{320}$, $|v-\delta|<2^{-259}$ and $v>2^{-81}$. The change in $4/\delta$ is less than $2^{-96}$. Thus the distances to the nearest integer must satisfy
$$
 \left\|4/v\right\|<2^{-22},\qquad
 \boxed{\left\|4/v+v/3\right\|<2^{-60}}. \tag{3}
$$
The second test is a single integer division with numerator $12T^2+z^2$ and denominator $3Tz$.

For speed the main program first truncates $v$ down to $t/2^{88}$ when $t\ge2^{56}$. This changes $4/v$ by at most $4\cdot2^{-88}2^{64}=2^{-22}$, so a filter of radius $2^{-18}$ is safe. The audit truncates to 112 bits after the point only for values at least $2^{-40}$ after truncation. Its error is at most $2^{-30}$ and it uses radius $2^{-21}$.

## 5. Certificates and independent enumeration methods

**Logarithms.** In [the primary implementation](two_powers.cpp) $T=2^{384}$. Split $\log p$ at the power of 2 immediately below or equal to $p$, and use $2\operatorname{atanh}(t)=2\sum_{k\ge0}t^{2k+1}/(2k+1)$ for both terms, with $0\le t\le1/3$. Work with 32 extra bits and 150 terms. The [audit](audit_two_powers.cpp) uses $T=2^{320}$, the power of 2 above or equal to $p$, subtraction, 40 extra bits and 128 terms. Both discarded tails are below one unit at the respective working scales by the geometric series. The first recurrence multiplies by $t^2$ rounding down, the other by $t$ rounding up. A power error is at most $1/(1-1/3)$ working units. Including division rounding and the factor 2 gives fewer than 1000 working units per series. Combining with at most 20 copies for the logarithm of 2 and rounding to the final scale gives error less than 1.

**Primary enumeration.** Start with the vectors $(d,0),(0,e)$ and their opposite signed errors $aP-bQ$. Keep a basis $u,v$ with absolute errors $z_u\ge z_v$. Replace $u$ by $u+\lfloor z_u/z_v\rfloor v$, then swap. This is Euclid's algorithm and the basis remains nonnegative. For each gap certificate stop when $v$ first violates the exponent cap. A positive point with error smaller than $z_u$ would need a positive coefficient of $v$ and a nonnegative coefficient of $u$. Indeed opposite coefficient signs add the absolute errors, and two nonpositive coefficients cannot give a positive point. Such a point already violates the cap. The code checks the stated lower bound on $z_u$.

For (2) restart and stop at $z_v\le W<z_u$. The same sign argument requires $ju+kv$ with $j\ge0,k\ge1$. The first coordinate and $|jz_u-kz_v|\le W$ imply
$$
 j\le\frac{A z_v+W v_a}{u_a z_v+v_a z_u}.
$$
For each $j$, the allowed $k$ start at $\max(1,\lceil(jz_u-W)/z_v\rceil)$ and stop at the error and coordinate limits. The lower limit is nondecreasing and the coordinate upper limits nonincreasing.

**Audit.** Set $D_0=dP,E_0=eQ$. For $1\le i\le M$ the exact number of integer $j$ with $|iD_0-jE_0|\le w$ is summed by
$$
 \sum_{i=1}^{M}\left(\left\lfloor\frac{iD_0+w}{E_0}\right\rfloor-
 \left\lfloor\frac{iD_0-w-1}{E_0}\right\rfloor\right).
$$
The function `sumfloor` removes integer parts and counts the remaining lattice points by exchanging the two axes. For the gap certificates take $M=\lfloor2^{\mathrm{cap}}/d\rfloor$ with the corresponding error cutoff. A zero count proves the claim even without bounding $j$.

For (2) take $M=\lfloor A/d\rfloor,w=W$. Keep the last convergent $h/k$ of $D_0/E_0$ with $k\le M$ and explicitly check $M|kD_0-hE_0|<E_0$. Then $|ih-jk|\le kW/E_0+1$. For each possible value of $ih-jk$, invert $h$ modulo $k$ (trivial for $k=1$) and step by $(k,h)$. Check the exact error, test (3) and require the number visited to equal the floor sum for **each** prime pair. This program drops the upper bound on $b$ in (2) but checks that the visited exponents lie between 200 and $2^{60}$.

## 6. Reproduction and limits

| Bases | Pairs | Coprime orders | Exponent points | Main test within $2^{-22}$ | Survive (3) |
|---|---:|---:|---:|---:|---:|
| Odd primes through 10000 | 753378 | 335571 | 244658481 | 127 | 0 |
| 2 and an odd prime through 1000000 | 78497 | 78497 | 92082485 | 47 | 0 |

The fourth column counts exponent pairs attached to a base pair, before choosing positions. Both orientations and both gaps are covered by the integer $4X/h+2$. The audit uses its own looser preliminary radius, so the two programs have different counts entering the final division. The two exact enumeration totals agree.

Use a 64-bit Linux platform with 64-bit GMP limbs, GNU C++17 and GMP development headers. Assertions must remain enabled. The last two command arguments specify the odd-pair bound and the bound paired with 2. Compare the [main output](two_powers.log) and [audit output](audit_two_powers.log).

~~~sh
for src in two_powers audit_two_powers
do
  g++ -O3 -std=c++17 -Wall -Wextra "$src.cpp" -lgmpxx -lgmp -o "/tmp/$src" || exit 1
  "/tmp/$src" 10000 1000000 > "/tmp/$src.log" || exit 1
  diff -u "$src.log" "/tmp/$src.log" || exit 1
done
~~~

Both calculations share the mathematical argument. OpenAI ChatGPT (Codex, GPT-6) developed and wrote the argument and both implementations and ran the automated checks. Independent mathematical review is pending. No claim of priority or solution of the unrestricted problem is made.
