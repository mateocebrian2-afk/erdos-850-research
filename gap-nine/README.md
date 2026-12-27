# Erdős #850 | Where can 2 and 3 change when only nine primes occur?

27 December 2026 · Proposed partial results for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed the arguments and implemented the checks. Independent mathematical review is pending.

## 1. Two restrictions

Let $M>N\ge3$ be integers. For $h=-1,0,1$ let $X_h=N+h$, $Y_h=M+h$ have the same prime divisors. Choose consecutive shifts $i<j$ and let $k$ be the remaining endpoint. Put
$$
g_h=\gcd(X_h,Y_h),\quad F_h=Y_h/\gcd(Y_h,X_h^2),\quad Z=F_iF_j,\qquad
n=X_k,\quad m=Y_k,\quad g=g_k .
$$
Assume throughout that
$$
Z\le M^{1/100},\qquad n=g a^2,\quad m=g b^2,\quad (a,b)=1,
$$
and exactly **eight distinct primes** change exponent at some shift. The total number of primes counts the union of the supports, including unchanged primes. Use natural logarithms and write
$$
x=\log M,\qquad L=\log(4Z),\qquad H=1+\log(4x).
$$

**A. Location, for sufficiently large $M$.** If at most nine primes occur in total, there are exactly nine. Exactly one of 2 and 3 changes, the other is the only unchanged prime. We show that the changing one **must be one of the four selected extreme changes**. It cannot be one of the four retained rises at $i,j$. Thus all four retained rising primes tend to infinity along any such sequence. The assertion has no effective height threshold.

**B. Size, at every height.** If **either 2 or 3 changes**, irrespective of the total number of primes, then
$$
\boxed{x< 2.5\cdot 10^{12} L^2 H.} \tag{1}
$$
In particular if $x\ge 2.5\cdot10^{12} L^2H$, both 2 and 3 are unchanged and there are at least **ten** primes in total. This applies eventually whenever $\log Z=o(\sqrt{x/\log x})$. The previous general eight-change estimate in [PR 113, PAIRS](../gap-extremes/PAIRS.md) uses $L^3 H$ and requires no fixed small prime. Neither estimate subsumes the other.

The location argument works even when $Z$ is as large as $M^{1/100}$. A change of 2 can occur twice between even endpoints. In A we classify it by its selected occurrence, allowing a secondary change at the other endpoint. The four extreme roles remain open in general. [The switch note](SWITCH.md) bounds the unchanged prime power away from $k$ when the other small prime is selected there. When 2 is the selected rise at $k$ and $n$ has exactly one factor of 2, it also rules out 3 at the center for sufficiently large matches. No general solution of #850 is claimed.

## 2. Inputs and notation

We use [PR 115, §§1–2](../gap-escape/README.md) and [PR 113, PAIRS §§2–3](../gap-extremes/PAIRS.md). The following is the precise information needed.

* $M>2^{800}$ and $g\le2\sqrt Z$. At each $h=i,j$ there are two retained rises, with $r=\nu_p(X_h)$ and $w=\nu_p(Y_h)>r$ satisfying $p^r>M^{1/5}$ and $p^w>M^{2/5}$. A rise at 2 also changing at $k$ is excluded from this list.
* The four integers $X_i/g_i,X_j/g_j,n/g,m/g$, after removing the smaller duplicated power of 2 if necessary, are powers of four distinct primes $P_1,P_2,P_3,P_4$. These are the selected extreme primes, disjoint from the four retained rises. The only possible duplicate in this list of integers is between a fall in the pair and a rise at $k$. We have
$$
P_1P_2(P_3P_4)^2<4Z.
$$
* If 2 is not a selected fall in the pair, no power is removed from $n/g,m/g$. Thus $n/g=P_3^{2\alpha}$ and $m/g=P_4^{2\beta}$ for positive integers $\alpha,\beta$. This includes the case where 2 does not change.

For A we also use the fact that, eventually, at most one of the eight changes lies in any fixed finite set $S$ of primes. [The explicit forms](FORMS.md) give a fixed-dimensional proof of the precise consequence of PR 115 needed here, including the choices for $S=\{2,3,5\}$. As 2 and 3 occur, the nine-prime hypothesis then forces just one of these two primes to change and the other to be the only unchanged prime. In particular 5 is absent. Part B does not use this asymptotic result.

## 3. Two congruences remove one variable prime

Suppose, contrary to A, that there are infinitely many such matches with a retained rise at a fixed $p=2$ or $3$, at a fixed $h=i$ or $j$. Write $u$ for the other prime among 2 and 3. Discarding finitely many matches, $u$ is the only unchanged prime. Put $t=|h-k|$, $\sigma=(h-k)/t$, and $R=r-\nu_p(t)$. Then
$$
R\log p>x/5-\log 2>0.19x,\qquad n/t\equiv m/t\equiv-\sigma\pmod{p^R}.
$$
These are congruences in the $p$-adic integers. When $p\mid t$, both $n,m$ have valuation exactly one at $p$.

At $k$ only $P=P_3$ and $Q=P_4$ change, and neither is 2 or 3. The common contribution of $p$ cancels against $t$ (also when both valuations are zero). All other factors apart from $P,Q$ are accounted for by $u$. Thus
$$
n/t=u^e P^A Q^B,\qquad m/t=u^e P^{A'}Q^{B'},
$$
where
$$
e=\nu_u(g)-\nu_u(t)\ge-1,\qquad A>A'>0,\qquad B'>B>0.
$$
Set $D=AB'-A'B>0$. Raise the first congruence to $B'$ and the second to $B$ and divide, and do the corresponding elimination of $P$. Squaring removes the common sign. This gives
$$
P^{2D}u^{2e(B'-B)}\equiv
Q^{2D}u^{2e(A-A')}\equiv1\pmod{p^R}. \tag{2}
$$
In particular we can use **the smaller prime** in the next step. Write $q=\min(P,Q)$ and let $d$ be its corresponding difference, $B'-B$ or $A-A'$. Then $1\le d\le D$.

If $e=0$ the lifting formula gives
$$
R\log p\le\log(q^2-1)+\log D\le L+2\log(2x)<0.19x,
$$
a contradiction. Indeed $q^2\equiv1\bmod p$ and $q^2\equiv1\bmod8$ for $p=2$. All four individual exponents are below $2x$, and $L\le x/100+\log4$. This part is effective whenever the displayed factorization holds.

## 4. Bounding the determinant, then taking a root

We give details of both steps since the degree of the root must be fixed **before** using rational approximation. We use [Bugeaud–Laurent, Theorem 3 and Corollary 1, p. 4](https://irma.math.unistra.fr/~bugeaud/travaux/logpadicdef.pdf#page=4), also given in [Y. Bugeaud, Theorem H, p. 6](https://www.birs.ca/workshops/2012/12ss131/files/bugeaud_LFL.pdf#page=6). For multiplicatively independent rational $p$-units $z_1,z_2$, positive integer exponents $b_1,b_2$ and $J_i\ge\max(h(z_i),\log p)$ with $h$ the absolute logarithmic height, put $B_*=b_1/J_2+b_2/J_1$. The degree-one case gives
$$
\nu_p(z_1^{b_1} z_2^{b_2}-1)\log p
\le \frac{24p J_1J_2}{(\log p)^3}
\max\{\log B_*+\log\log p+0.4,10\log p,10\}^2. \tag{3}
$$
Inverting a rational base to accommodate a minus sign preserves its height. In particular for $p=2,3$ the factor before $J_1J_2$ is below 220 and the maximum is at most $\max\{\log B_*+0.5,11\}$.

Suppose $e\ne0$. Take $z_1=q$, $z_2=u^{\operatorname{sgn}e}$, $b_1=2D$, $b_2=2|e|d$ in (3). These are independent units because $p,q,u$ are distinct primes. Take $J_1=\log q$, $J_2=\log3$ and put $T=x/\log q$. The four exponents $A,B,A',B'$ are at most $2T$, so $D\le4T^2$, $d\le2T$. Also $|e|\le2x$. Hence $B_*\le16 T^2$, and (2) gives
$$
0.19 T<242\max\{\log(16T^2)+0.5,11\}^2.
$$
This forces $T<10^7$ by substitution and monotonicity of the right side divided by $T$ above that point. All four exponents are now bounded, even though neither prime was fixed.

On an infinite subsequence fix $A,B,A',B'$, the ordering of $P,Q$, and the remainder $c$ in $ed=jD+c$, $0\le c<D$. Set
$$
z=q u^j,\qquad f(X)=u^{2c}X^{2D}-1 .
$$
By (2), $\nu_p(f(z))\ge R$. If $e\ge0$, then $0\le j\le e$ and $z$ is an integer dividing $g$. If $e=-1$, then $j=-1$, so $z=q/u$. In both cases its multiplicative rational height satisfies
$$
\mathcal H(z)\le g\le2\sqrt Z,\qquad \log\mathcal H(z)\le x/200+\log2.
$$
The values are distinct along a further subsequence since $q>M^{1/10^7}$. They are $p$-adic units. Compactness gives a subsequence converging $p$-adically to a root $\xi\in\mathbb Q_p$ of the **fixed** polynomial $f$. This root is simple, so factoring off $X-\xi$ gives $\nu_p(z-\xi)\ge R-O(1)$. Equality $z=\xi$ is impossible by the valuation at $q$ of $u^{2c}z^{2D}$.

Now apply [the $p$-adic Roth theorem of Ridout, Evertse Theorem 9.1](https://pub.math.leidenuniv.nl/~evertsejh/dio17-9.pdf#page=1) with real target 0, local target $\xi$ and exponent 3. Indeed
$$
|z|\cdot|z-\xi|_p\le \mathcal H(z)\exp(-0.19x+O(1))<\mathcal H(z)^{-3}
$$
eventually. This contradicts finiteness. Finally, any other fixed prime appearing infinitely often as a retained rise would lie, together with the changing member of $\{2,3\}$, in a fixed finite set. This contradicts §2 and proves A.

## 5. An explicit inequality with no height cutoff

Whenever 2 changes, take $p=2$. Otherwise take $p=3$ if it changes. This priority ensures the untrimmed powers at $k$ whenever we need them. There are three cases.

**A retained rise.** The ratio $m/n=P_4^{2\beta}P_3^{-2\alpha}$ satisfies
$$
\nu_p(m/n-1)\log p\ge r\log p-\log 2>0.19x
$$
since $p^r\mid m-n$ and $n\equiv k-h\bmod p^r$. The two bases are $p$-units and both are at least $p$ by our priority. Use (3) with $P_4,1/P_3$ and $J_1=\log P_4$, $J_2=\log P_3$. Put $U=x/(J_1J_2)$. Then $B_*\le4U$ because $2\beta J_1,2\alpha J_2\le\log(2M)$. Thus
$$
0.19 U<220\max\{\log(4U)+0.5,11\}^2 .
$$
As in §4 this forces $U<10^6$. In particular $x<10^6 L^2/16$ because $J_1+J_2<L/2$.

**A selected fall at $i$ or $j$.** Use [the two real comparisons in PR 113, PAIRS §§2–4](../gap-extremes/PAIRS.md). For clarity, write
$$
W=Z(M-N)^2/(Y_iY_j),\qquad \theta=1-\sqrt{W/Z}.
$$
We have $0<W<Z$ with $W$ an integer, and $\theta$ irrational of logarithmic height at most $L/2$. For $h=i,j$ respectively write $V_s=ZX_h^2/Y_h=C_sP_s^{b_s}$ for $s=1,2$. The coefficients are positive integers at most $(4Z)^4$ including any trimmed power. We have
$$
0<|V_1/V_2-1|<e^{-0.9x},\qquad 0<|n/(m\theta)-1|<e^{-0.9x}.
$$
Nonvanishing follows from $V_2-V_1=Z-W$ and irrationality, respectively. All powers in these comparisons have exponents below $4x$ in absolute value.

Use [Matveev's estimate, Ddamulira and Luca, Theorem 3.5](https://pure.mpg.de/rest/items/item_3181483_3/component/file_3181484/content#page=6), with $K=1.4\cdot30^6\cdot3^{9/2}$. The first comparison uses the three rational numbers $P_1,P_2,C_1/C_2$, with parameters $\log P_1,\log P_2,4L$. A unit coefficient can be omitted, decreasing the bound. Thus
$$
0.9x<4KHL\log P_1\log P_2\le 4K(\log3)HL^2 .
$$

**A selected extreme at $k$.** Here $n/m=P_3^{2\alpha}P_4^{-2\beta}$. In the second comparison take $P_3,P_4,\theta$ in degree two with parameters $2\log P_3,2\log P_4,L$. The last is valid since $|\log\theta|\le 2h(\theta)\le L$. Thus
$$
0.9x<16(1+\log2)KHL\log P_3\log P_4
\le 8(1+\log2)K(\log3)HL^2 .
$$
The last inequality uses $P_3P_4<\sqrt{4Z}$ and $p\le3$. Dividing by $0.9$ gives a constant below $2.5\cdot10^{12}$. This proves B. Both 2 and 3 occur in three consecutive integers, which gives the claimed total count.

## 6. Reproduction and follow-up to public reviews

[check.py](check.py) certifies the numerical margins by rational arithmetic and the eight ranks in [FORMS](FORMS.md) by modular elimination. The mathematical arguments still need review, in particular the choice of a fixed polynomial before applying Ridout. The checks below for earlier PRs are separate from the new argument.

| Public review | Follow-up in this directory |
|---|---|
| [110 · vs8ywc](https://erdosproblemaday.com/submission/vs8ywc) | [Third full-range computation](FULL110.md) with a radical sieve, 3,473,400 distinct centers and zero matches under the stated hypotheses |
| [111 · hwy4pu](https://erdosproblemaday.com/submission/hwy4pu) | [Third computation on the requested slice](SLICE111.md) for $D\le2^{16}$ and $M<2^{128}$, 205,345 records, none unresolved |
| [112 · ii8y4g](https://erdosproblemaday.com/submission/ii8y4g) | [Symbolic checker](identities.py) for equation (1), projective nonvanishing and the height recurrence in the main proof. The nonvanishing tests use the middle coefficient for $xy\ne0$ and a corner otherwise. |
| [113 · k18bfy](https://erdosproblemaday.com/submission/k18bfy) and [114 · 6kcjy4](https://erdosproblemaday.com/submission/6kcjy4) | The same script derives the approximants by primitive kernels and checks divisibility, norm bounds and coefficient signs. It uses no stored coefficients from the earlier programs. See the [symbolic log](identities.log). |
| [115 · 9knuwb](https://erdosproblemaday.com/submission/9knuwb) | [Places and explicit linear forms](FORMS.md) with fixed dimensions and a positive margin of $35.16x$ up to bounded errors |

Run in this directory with Bash, 64-bit Linux, C++17, GNU MP, Python 3.9+ and SymPy (tested with 1.14). Use assertions. The four logs should match exactly.

~~~sh
set -eo pipefail
python3 check.py | diff -u check.log -
python3 identities.py | diff -u identities.log -
python3 slice111.py | diff -u slice111.log -
g++ -O3 -std=c++17 full110.cpp -lgmpxx -lgmp -o /tmp/full110
/tmp/full110 | diff -u full110.log -
~~~

These are internal cross-checks. The separate public verdicts linked above are for the earlier submissions.
