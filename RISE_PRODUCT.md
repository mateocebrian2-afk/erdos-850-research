# How much the primes with large increases must contribute

26 December 2026 · Erdős #850 · Proposed partial results for review

Write $M>N\ge 3$, $X_i=N+i$, $Y_i=M+i$ for $i=-1,0,1$. Assume matching prime supports term by term. At each position use $r=\nu_p(X_i)$, $s=\nu_p(Y_i)$. For real $K,L\ge1$ put
$$
D_K=\prod_{i,p}p^{(r-Ks)_+},\qquad
F_L=\prod_{i,p}p^{(s-Lr)_+},\qquad z_+=\max(z,0).
$$
The products count occurrences separately. In particular $F_2=\prod_i\big(Y_i/\gcd(Y_i,X_i^2)\big)$. For a finite prime set $S$, write $F_{L,\mathrm{out}}$ for the product restricted to $p\notin S$.

## 1. Results

**An effective inequality for an individual match.** For $K\ge1$ put $m_K=\max(5K+1,8(K-1))$. Then
$$
\boxed{F_2D_K^{8/m_K}>\tfrac1{24} M^{1+4/m_K}.} \tag{1}
$$
In particular
$$
 F_2D_{5/2}^{16/27}>\tfrac1{24} M^{35/27},
 \qquad F_2\sqrt{D_3}>\tfrac1{24}M^{5/4}.
$$
This controls the product over all positions. The [companion certificates](THREE_RISES.md) treat each position separately under the assumption $D_{5/2}=1$.

**Removing any fixed finite set of primes.** For fixed $K,L\ge1$ and fixed $S$, we obtain
$$
\boxed{F_{L,\mathrm{out}}D_K^{\sqrt{L/K}}\ge M^{(3-\sqrt{KL})/2-o(1)}.} \tag{2}
$$
This is an ineffective assertion as $M$ tends to infinity along matches. It is informative for $KL<9$. Without removing any primes the 3 in the exponent can be replaced by 5. Section 4 specifies the earlier input.

For $L=2$ the elementary estimate (1) gives a positive exponent outside $S$ for **every** fixed $K$, even when $2K\ge9$. If $D_K=1$, for each fixed $L\ge2$ the resulting bound is
$$
 F_{L,\mathrm{out}}\ge M^{2-L+2L/m_K-o(1)}.
$$
In particular all rises beyond $L$ cannot be confined to a fixed finite set of primes along an unbounded family whenever $L<2m_K/(m_K-2)$.

For instance, if no lower exponent exceeds $5/2$ times the upper one, the primes outside $S$ must contribute at least $M^{(3-\sqrt5)/2-o(1)}$ to $F_2$. More generally, if $K=5/2$ and $L<18/5$, there are only finitely many matches with no falls beyond $K$ and with all rises beyond $L$ confined to $S$. This does not give a numerical cutoff, exclude a single exception or handle a different set $S$ chosen for each pair.

## 2. Two divisibilities and their combination

Define
$$
g_i=\gcd(X_i,Y_i),\quad a_i=X_i/g_i,\quad b_i=Y_i/g_i,\quad
u_i=\gcd(g_i,b_i),\quad c_i=g_i/u_i,
$$
and put
$$
G=\prod_i g_i,\quad A=\prod_i a_i,\quad C=\prod_i c_i,\quad
t=\frac{2(M-N)}G,\quad U=u_{-1}u_1,\quad v=u_0.
$$
The gcds divide the common gap. Only the two endpoints can overlap and their common factor is at most 2, so $t$ is a positive integer. The $u_i$ are pairwise coprime. Indeed any shared prime would have to be 2, and could not increase at both endpoints because one upper endpoint would have valuation one. We have
$$
G=CUv,\qquad AG=N^3-N,\qquad 2(M-N)=tG.
$$
This normalization gives
$$
 2b_i \prod_{l\ne i}a_l=2A+t\prod_{l\ne i}X_l .
$$
At either endpoint the other two lower entries have product 2 modulo $u_i$. At the center the corresponding product is $-1$ modulo $v$. Thus
$$
 U\mid 2(A+t),\qquad v\mid 2A-t. \tag{3}
$$
These full prime-power divisibilities extend the prime-support test of [RATIONAL_SLOPE.md](RATIONAL_SLOPE.md). The second right hand side is nonzero. Otherwise $M=N^3$, and the two factors $N^2\pm N+1$ of $M\mp1$ could have only prime 3 by reduction at the corresponding lower endpoints. This would require 3 at both endpoints.

Here is the extra consequence from using the two congruences simultaneously. Write $l=(2A-t)/v$ and $H=N/v$. As $U\mid N^2-1$ and $2A-t\equiv-3t\bmod U$, the equality $lN=(2A-t)H$ gives
$$
 U\mid l^2-9t^2H^2,\qquad
 \boxed{Uv^2\mid (2A-t)^2-9t^2N^2.} \tag{4}
$$
The last expression is nonzero. The negative sign in $2A-t=\pm 3tN$ is impossible. The positive sign gives $2A=t(3N+1)$ and $M-N=(N^3-N)/(3N+1)$. Then $3N+1$ divides $27(N^3-N)$, which reduces to 8, impossible for $N\ge3$.

## 3. Proof of the effective inequality

Two useful identities or inequalities are
$$
 F_2=\frac{(M^3-M)C}{G^2}>\frac{M Ct^2}{4},
 \qquad A\le D_K C^{K-1}. \tag{5}
$$
Indeed $Y_i/\gcd(Y_i,X_i^2)=b_i/u_i$ by coprimality of $a_i,b_i$. For the strict inequality use $(M-N)^2<M^2-1$. At a prime with $r>s$ the exponent in $c_i$ is $s$, and $r-s\le(r-Ks)_++(K-1)s$. This gives the second inequality.

Put $J=Ct^2$. We show $M^4\le 36864 D_K^8 J^{m_K}$.

* If $A\le t$, (3) gives $U\le4t$, $v\le2t$ and $G\le8Ct^2$. Thus $N^3-N\le8Ct^3$, $N\le3Ct^3$ and $M\le7Ct^3$. Now use $m_K\ge6$.
* If $t<A\le tN$, (3) and (4) yield $U\le4A$ and $Uv^2\le9t^2N^2$. Thus $G=C\sqrt{U}\sqrt{Uv^2}\le6CtN\sqrt A$. Consequently $M\le4Ct^2N\sqrt A$. Also $N^3\le3AM/t$ by $N^3-N=2A(M-N)/t$. Combining these gives $M^4\le4^6\,3^2 C^6t^{10} A^5$. Use (5), $D_K\ge1$ and $m_K\ge5K+1$.
* If $A>tN$, then $M=N+t(N^3-N)/(2A)<N^2$, hence $M^4\le A^8\le D_K^8 C^{8(K-1)}$. This suffices since $8(K-1)\le m_K$.

Take the power $1/m_K$ and use the first inequality in (5). Since $4\cdot36864^{1/m_K}\le4\cdot36864^{1/6}<24$, this proves (1).

## 4. Proof outside a fixed set of primes

We use the proposed [multiplicity integral, Sections 2–3 of PR 79](https://github.com/mateocebrian2-afk/erdos-850-research/blob/2000619095d720fee555fbf1c7c79116b02a1f07/MULTIPLICITY_INTEGRAL.md). This dependency is pinned because that PR targeted a research branch. The proof there uses Siegel's theorem to exclude an infinite family on a fixed algebraic curve, followed by polynomial interpolation. We need only the inequality for two intervals, not a limit in the mesh size.

Let $h=\log_N M$, $z=1/K$, $w=\sqrt{KL}$ and $\lambda=(1+w)/2$. First assume $N$ tends to infinity with $h$ bounded. Write
$$
 B_i(x)=\sum_{s/r\ge x}r\log_N p.
$$
On the two intervals $[0,z]$ and $[z,L]$, let $b_i$ be the function equal to the respective interval averages of $B_i$. Omit the second interval if $L=z$. The earlier inequality gives
$$
 \sum_i\int_0^L b_i(x)^2\,dx\le h+o(1).
$$
Here and below endpoints of the intervals have no effect on the integrals. We also have
$$
 \sum_i\int_0^z(1-b_i(x))\,dx=z\log_N D_K+o(1),\qquad
 \sum_i\int_0^L b_i(x)\,dx=3h-\log_N F_L+o(1).
$$
These follow by integrating each indicator to obtain $\min(xr,s)$ at upper limit $x$ and using $\prod X_i=N^3-N$, $\prod Y_i=M^3-M$.

On the first interval use the tangent line at 1 for the concave function $b-\lambda b^2$, and on the second use its maximum. The two upper bounds are
$$
1-\lambda+(2\lambda-1)(1-b),\qquad 1/(4\lambda).
$$
Since $z(1-\lambda)+(L-z)/(4\lambda)=0$, summation gives
$$
3h-\log_N F_L\le\lambda h+wz\log_N D_K+o(1).
$$
This proves the stronger full-product assertion. For unbounded height ratios, $F_L\ge(M^3-M)/(N^3-N)^L$ gives the same conclusion directly when $h$ tends to infinity. Any violating sequence has a subsequence of one of these two types, using the fixed-curve lemma for bounded $N$.

Finally [Bugeaud, Evertse and Győry, Theorem 2.1(i)](https://arxiv.org/pdf/1708.08290#page=3), applied to the squarefree polynomial $T^3-T$ and a fixed finite set $S$, gives
$$
 [M^3-M]_S\le M^{1+o(1)},
$$
where brackets denote the largest divisor supported on $S$. For $S$ empty use 1. Since $F_L/F_{L,\mathrm{out}}\le [M^3-M]_S$, (2) follows.

For the additional assertion when $D_K=1$, use
$$
(s-2r)_+\le (1-2/L)s+(2/L)(s-Lr)_+ \qquad(L\ge2)
$$
outside $S$ and the bound $s$ at primes of $S$. This gives
$$
 F_2\le (M^3-M)^{1-2/L}[M^3-M]_S^{2/L}F_{L,\mathrm{out}}^{2/L}.
$$
Combining this with (1) and the same theorem on the part supported in $S$ gives the claimed exponent. This last assertion needs no input from PR 79.

## 5. Status

The effective and asymptotic arguments have different inputs. In particular (1) does not depend on PR 79 or the external theorem on prime parts. See [check_rise_product.py](check_rise_product.py) and [the log](check_rise_product.log) for reproducible checks. The main obstacle left by (2) is that both the set of primes with large increases and the primes of large decreases can vary with the putative pair.

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the checks under Mateo Cebrián Fraile's direction. Independent mathematical review is pending.
