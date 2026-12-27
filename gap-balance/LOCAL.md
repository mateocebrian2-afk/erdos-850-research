# Finite prescriptions with six fundamental units and exact $T=1$

27 December 2026 · Companion to [the main note](README.md) on Erdős #850

## 1. Statement

Take a finite set $S$ of odd primes. For every $p\in S$ prescribe one shift $h_p\in\{-1,0,1\}$ and two arbitrary positive integers $v_p,w_p$. There are infinitely many pairs of integers $M>N\ge3$ for which, writing $X_h=N+h$, $Y_h=M+h$, we have all of the following properties simultaneously.

* Each $p\in S$ has $\nu_p(X_{h_p})=v_p$, $\nu_p(Y_{h_p})=w_p$ and is absent at both other shifts in both triples. The supports also agree at 2 in all three positions.
* With $\Delta=M-N$, $g_h=\gcd(X_h,Y_h)$, the quotient $T=2\Delta/(g_{-1}g_0g_1)$ equals one.
* Every one of the three internal pairs in **each** triple has Pell index one. None of their fields has a unit of norm $-1$.

This permits arbitrarily many prescribed exact doublings $w_p=2v_p$, as well as arbitrary increases and decreases at different primes at each position. The finite set can be chosen as large as desired before the construction. The resulting pairs can all be required to fail full support matching at a specified further odd prime outside $S$.

## 2. A progression with exact gcds

Set
$$
\Delta=4\prod_{p\in S}p^{\min(v_p,w_p)},\qquad M=N+\Delta,\qquad N\equiv1\pmod4.
$$
For each $p\in S$ write $h=h_p$. If $v_p>w_p$, impose $N+h\equiv p^{v_p}\pmod{p^{v_p+1}}$. The valuation of $\Delta$ is $w_p$, so the sum $M+h$ has valuation $w_p$. If $v_p<w_p$, impose $M+h\equiv p^{w_p}\pmod{p^{w_p+1}}$ and subtract $\Delta$ to get the required valuation of $N+h$.

If $v_p=w_p=e$, take $N+h\equiv a p^e\pmod{p^{e+1}}$ with
$$
a\not\equiv0,\ -\Delta/p^e\pmod p.
$$
This is possible even for $p=3$. The three shifts are distinct modulo each odd prime. Thus $p$ occurs only at the prescribed position in both triples. Finally take an odd prime $l\notin S$ and require $N\equiv0\pmod l$. Then $l\nmid M$ since $l\nmid\Delta$. All congruences combine into one progression for $N$ by the Chinese remainder theorem.

Every $g_h$ equals $\gcd(N+h,\Delta)$. Each odd prime power of $\Delta$ occurs in exactly one $g_h$ with its full exponent. The valuations of $g_{-1},g_0,g_1$ at 2 are $2,0,1$ respectively. Hence $g_{-1}g_0g_1=2\Delta$, as claimed.

This also corrects the final remark in [PR 105, §4](../gap-trace/README.md). In fact $T$ is integral for **any** two integer centers $M>N\ge3$, independently of global support matching. All three gcds divide $\Delta$, the middle gcd is coprime to both others, and the two extreme gcds have common divisor at most 2. Thus their product divides $2\Delta$. The progression above gives the stronger equality.

## 3. Excluding proper powers in all six pairs

For each internal pair $a,a+d$ with $d=1$ or 2 put
$$
\Theta=\frac{2a+d+2\sqrt{a(a+d)}}d,\qquad
\operatorname{Tr}\Theta=4a/d+2 .
$$
Here $a(a+d)$ is nonsquare, lying strictly between consecutive squares. The unit $\Theta>1$ has norm one and integral trace, so is totally positive in the full quadratic integer ring. Its trace is affine in $N$ with nonzero slope since $\Delta$ is fixed.

Let $N\le A$. If $\Theta$ is a proper power of a totally positive unit $\eta>1$, say $\Theta=\eta^r$ with $r\ge2$, then $\operatorname{Tr}\eta$ is an integer at least 3. Consequently $\eta\ge(3+\sqrt5)/2$, $r=O(\log A)$ and $\operatorname{Tr}\eta=O(\sqrt A)$. Each exponent and trace determine $\Theta$ at the chosen embedding and hence at most one $N$ for this pair. There are $O(\sqrt A\log A)$ such exceptions.

If the field has a unit of norm $-1$, the generator of the totally positive units greater than one is the square of a unit by the real quadratic unit theorem. Thus $\sqrt\Theta$ would be an algebraic integer in the same quadratic field. Its trace would be its sum with or difference from its reciprocal, namely $2\sqrt{(a+d)/d}$ or $2\sqrt{a/d}$. This requires $4(a+d)/d$ or $4a/d$ to be an integer square. Each is affine in $N$ with nonzero slope, giving $O(\sqrt A)$ further exceptions.

The total across the six pairs is still $O(\sqrt A\log A)$, with constants allowed to depend on the fixed prescriptions. The progression has positive density, so infinitely many pairs survive.

## 4. The missing global conditions

For any two consecutive shifts $i<j$, coprimality gives the exact reduced denominator
$$
Z=\prod_{h=i,j}\frac{Y_h}{\gcd(X_h^2,Y_h)}
 =\frac{Y_iY_j}{\gcd(\Delta^2,Y_iY_j)}
 \ge\frac{M(M-1)}{\Delta^2}.
$$
With $\Delta$ fixed this gives $\log Z=2\log M+O(1)$. In particular these examples miss the regime $\log Z=O(H)$, where $H=(\log\log M)^2/\log\log\log M$. They also fail matching at $l$ by construction.

Fixing the ratio $R=\Delta^2/(Y_iY_j)$ and varying a Pell power cannot give infinitely many index-one examples either. The field is then $\mathbb Q(\sqrt R)$ and its least totally positive unit $\varepsilon>1$ is fixed. Index one would force $4Y_i+2=\operatorname{Tr}\varepsilon$, fixing $Y_i$ and then $\Delta$. The finite prescription argument leaves open what can happen with varying $R$, a small denominator on the above scale and full matching.

## 5. A finite example for reproduction

The [checker](check.py) uses the centers $N=361132225521534938800367341225$, $M=N+96996900$. The tuples $(p,h,v_p,w_p)$ are
$$
(3,-1,1,2),\ (5,0,2,4),\ (7,1,3,1),\ (11,1,1,4),\
(13,0,4,1),\ (17,-1,4,1),\ (19,1,1,1).
$$
All six indices are one. For each trace $t$ the test excludes $t=P_a(u)$ for integer $u\ge3$ and every possible $a\ge2$, using $P_a(v+v^{-1})=v^a+v^{-a}$ and strict monotonicity on $[3,\infty)$. The bit length of $t$ bounds $a$ since $v\ge(3+\sqrt5)/2>2$. Also $u\le\sqrt{t+2}$ since $P_a(u)\ge P_2(u)$. The two square tests check the norm condition. Prime 23 divides $N$ and does not divide $M$.
