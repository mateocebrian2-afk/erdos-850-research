# Two rational ratios with a local test at every kind of prime

26 December 2026 · Erdős #850 · Computer-assisted result proposed for review

## 1. Statement

Let $x<y$ be positive integers, $X_k=x+k$, $Y_k=y+k$. At distinct $i,j\in\{0,1,2\}$ suppose each $X_k$ has the same prime divisors as $Y_k$. Reduce
$$
R=Y_j/X_j=r/s,\qquad U=Y_i/X_i=u/v,\qquad D=sv,\qquad P=R+U-2.
$$
Write $\Lambda$ for the largest $(\nu_p(Y_k)-\nu_p(X_k))/\nu_p(X_k)$ over the two positions and their primes.

**Proposed theorem.** Each row implies $\Lambda>77/10$. Equivalently, at least one final multiplicity strictly exceeds $87/10$ times its initial value.

| $P\ge 2^B$ with $B$ | Additional condition | Intervals |
| ---: | --- | ---: |
| 15000 | $D^{50000}\le P$ | 72 |
| 20000 | $D^{10000}\le P$ | 71 |
| 30000 | $D^{4000}\le P$ | 71 |
| 50000 | $D^{3000}\le P$ | 71 |

For integral ratios $D=1$, the first row suffices. The last row contains the entire region $P\ge 2^{600000}$, $D^{13000}\le P$ of [the earlier result](RATIONAL_TENTHS.md). No condition is placed on the number of primes in either ratio. The [three-position result](THREE_RATIOS.md) uses other parameters and does not require the hypotheses of this table.

## 2. Denominator estimate

Suppose $\Lambda\le77/10$. Put $d=j-i$, $z=(X_i+X_j)/d$, $h=U-R$. We have $z\in\mathbb Z$, $Dh\in\mathbb Z$, $zh=P$, $2R=2+(z-1)h$, $2U=2+(z+1)h$, and $R,U\ge P/4$. The numerators $r,u$ are coprime. A common prime would divide $X_i,X_j$ and hence be 2, forcing both $Y_i,Y_j$ to be multiples of 4 at distance 2.

As in [the earlier proof, §§2–3](RATIONAL_TENTHS.md), use the signed charts
$$
(z,h)=(\sigma(2T-1),\sigma(1-S)/(1-T)).
$$
The positive sign uses $(T,S)=(X_j/d,R)$, the negative sign $(-X_i/d,U)$. At a numerator prime $\ell$ with $\nu_\ell(S)=a>0$, $\nu_\ell(T)\ge\max(0,10a/77-\nu_\ell(d))$. If $\nu_\ell(T)>0$, then $1-T$ is a unit and $\nu_\ell(h-\sigma)\ge10a/77-\nu_\ell(d)$.

For clarity, the size window remains valid with the new constants. We have $|z|\ge (P/4)^{10/77}/2>P^{1/10}$. If $h=1$, the negative chart forces $u$ to be a power of 2 with exponent at most 15, impossible. The positive chart similarly excludes $h=-1$ using $r$. The nonzero integer $D^2(h^2-1)$ has valuation at least $10a/77-\nu_\ell(d)$ at every numerator prime (use integrality when $\nu_\ell(T)=0$). Hence
$$
D^2(1+|h|^2)\ge (ru)^{10/77}/2\ge(P/4)^{20/77}/2.
$$
As $P\ge2^{15000}$ and $D\le P^{1/3000}$, this forces $|h|>P^{1/10}$. Thus $t=\log_P|z|\in(0.1,0.9)$.

For each integer polynomial $F(Z,H)=\sum c_{ij} Z^iH^j$ with $J=\deg_H F$, both cleared chart expansions
$$
(1-T)^J F\big(\sigma(2T-1),\sigma(1-S)/(1-T)\big)
$$
have $10k+77l\ge n$ for each nonzero term $T^k S^l$. The supplied polynomials have a single parity of $i+j$, so the expansions differ at most by sign. At a numerator prime the valuation of $D^J F(z,h)$ is at least $n(a/77-\nu_\ell(d)/10)$. Indeed, if the bound is positive, $\nu_\ell(T)>0$ and the weight inequality proves it term by term. Otherwise integrality suffices.

Since $ru=RUD$ we retain the factor $D^{n/77}$. A nonzero value must satisfy
$$
|F(z,h)|\ge 2^{-117n/770}P^{2n/77}D^{n/77-J}.
$$
With $D^q\le P$, put $W=2n/77-\max(0,J-n/77)/q$. At both endpoints of each interval we check
$$
\delta_{ij}=it+j(1-t)-W<0,\qquad
\sum |c_{ij}|\,2^{B\delta_{ij}+117n/770}<1.
$$
The verifier rounds the exponents upwards and only increases very small summands by a lower clamp. The unrounded sum is convex. Since $|h|=P^{1-t}$ and $P\ge2^B$, the triangle inequality forces both polynomials in that interval to vanish.

## 3. Why one auxiliary prime suffices

For each pair $F,G$ the certificate specifies one odd prime $\ell$. An odd prime divides at most one of $X_i,X_j$, so it can occur in at most one of $r,s,u,v$. There are three cases.

1. **Unit ratios.** If the prime divides none, $h$ is integral at $\ell$ and $(2+(z-1)h)(2+(z+1)h)$ is a unit. The [residue check](check_faces.py) excludes every simultaneous zero modulo $\ell$, except possibly $(0,0)$ when both integer constant terms are zero and the linear coefficient matrix is invertible modulo $\ell$. In that case divide both equations by $\ell^{\min(\nu_\ell(z),\nu_\ell(h))}$ before reduction to get an impossible nonzero vector in the kernel.
2. **Denominator.** If $\ell\mid D$, one ratio has negative valuation and the other is a unit. Thus $\nu_\ell(h)<0$ and $z\equiv\pm1\bmod\ell$ since one lower entry is divisible by $\ell$. Dividing each polynomial by its own highest power of $h$ and reducing leaves only the leading coefficient in $H$ evaluated at $\pm1$. The two leading coefficients are never both zero there. Parity makes it sufficient to test $+1$.
3. **Numerator.** For $\ell\mid ru$ take the corresponding signed chart. Both $T$ and $S$ have strictly positive valuation, and neither is zero. In each cleared expansion keep only terms whose exponent pairs are minimal in the coordinatewise order. Every term of least valuation weight $k\nu_\ell(T)+l\nu_\ell(S)$ occurs in this list. After division by the prime to that weight, the reductions must vanish simultaneously at the two nonzero unit parts of $T,S$. The [initial-form test](check_faces.py) enumerates every possible pair of least-weight forms. The only possible changes are at positive slopes $(k-k')/(l'-l)$ for terms in the same list. All such slopes, every intermediate region and both exterior regions are checked. When a leading coefficient vanishes modulo $\ell$, that term contributes zero to the test. For every slope the two forms have no common point with both coordinates nonzero.

This last case uses the equality of prime supports. It avoids assuming that an auxiliary prime is outside a set of unknown size. Together the three checks contradict simultaneous vanishing and dispense with the earlier height estimate for a resultant.

## 4. Reproduction

Run at repository root with Python 3 and python-flint, assertions enabled.

~~~sh
python3 check_local_ratios.py > /tmp/local_ratios.out
diff -u check_local_ratios.log /tmp/local_ratios.out
~~~

[Interval lists](local_ratios.json) follow the table order. Each row gives the endpoints in units of $10^{-5}$, two records of threshold, file and zero-based polynomial index, and the prime. The verifier rechecks the coefficients and both size and local conditions. [Output](check_local_ratios.log).

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the checks under Mateo Cebrián Fraile's direction. Independent mathematical review is pending.
