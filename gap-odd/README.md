# Erdős #850 | An odd common exponent of 3 in an endpoint switch

27 December 2026 · Proposed partial results for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed the arguments and implemented the checks. Independent mathematical review is pending.

## 1. Scope and conclusions

Let $M>N\ge3$ have equal prime supports for $X_i=N+i$ and $Y_i=M+i$ at each $i=-1,0,1$. Take $k=\pm1$, $h=-k$, $n=X_k$, $m=Y_k$ and assume
$$
H=\sqrt{nm}\in\mathbb Z,\qquad
Z=\prod_{i=0,h}\frac{Y_i}{\gcd(Y_i,X_i^2)}\le M^{1/100}.
$$
Assume exactly eight distinct primes change exponent, at most nine occur altogether, 2 is selected at $k$, and the endpoint divisible by four switches between triples. Throughout, conclusions are for **sufficiently large** $M$, with ineffective thresholds. We use both orientations of the switch.

By [PR 123, proof §1](../gap-saturation/PROOF.md) and [its parity exclusion](../gap-saturation/CONSEQUENCES.md), the entry $W$ at $k$ having valuation one at 2 and its partner $R$ satisfy
$$
\{W,R\}=\{n,m\},\quad W=2\cdot3^G Q^L,\quad R=2^{2A+1}3^G Q^v,\quad
G,\ d=(L-v)/2\text{ odd},\quad L>v\ge1 .
$$
Here $Q>5$ is prime, $2^{2A},Q^{2d}>M^{.96}$, and $3^G Q^v\le\sqrt Z$. The prime 2 falls at $k$ precisely when $W=m$. Each of $0,h$ has exactly three primes outside $\{2,3\}$. One falls with $P^{r-w}>M^{.46}$, and two rise with $q^r>M^{.2},q^w>M^{.4}$, writing $r,w$ for lower and upper exponents. We call these two the retained rises. All seven outside primes escape every fixed set.

* **An odd upper exponent.** For $k=1$ and $W=m$, at least one of the two retained rises at the center has odd upper exponent. If three of the four rises double exactly and one exceeds doubling, the entire excess is at the center and is odd. Section 2 gives the sign information and a second exclusion for $k=-1$.
* **A restriction on common powers.** Write $g=\gcd(G,L)$. Either $g=1$ or $g$ is a single prime $\ell\ge101$ tending to infinity along any unbounded sequence with $g>1$. If $W=n$ and $g>1$, necessarily $k=1$, $G=L=\ell\equiv3\bmod4$, and $3Q=2^s+1$ for a prime $s$. If $k=-1$ and $g>1$, then $W=m$ and at least one retained rise at $h$ has odd upper exponent. With three exact doublings and one excess, the excess must then be odd and occur at $h$. See [the common-power proof](POWERS.md), including the alternatives for $W=m$.
* **Simultaneous divisibility.** Put $J_*=\gcd(GA,Gd,AL)$ and let $D_0$ be the gcd of the two-row minors of the center exponent matrix (rows indexed by entries). Then $\gcd(J_*,D_0)=1$ and both retained primes at $h$ are $1\bmod 2J_*D_0$. See [the lattice argument](ORDERS.md) for a version in either order.

These restrictions leave the coprime case and possible growing prime exponents open. They do not prove existence of a match or resolve the original problem.

## 2. Two parities in each odd part

Use the positive odd integers
$$
C=W-k,\quad D=R-k,\quad
E=(3^G Q^L-k)/2^s,\quad s=\nu_2(3^G Q^L-k),\quad F=4^A3^G Q^v-k .
$$
The entries opposite $k$ are $2^{s+1}E,2F$. By [PR 115, PARITY §3](../gap-escape/PARITY.md) the odd part of either entry at endpoint $i$ is $i\bmod4$. Thus $s\ge2$,
$$
Q^L\equiv-k\bmod4,\quad C\equiv k,\ D\equiv F\equiv-k\bmod8,\qquad E\equiv-k\bmod4 .
$$
Suppose $L$ is odd, automatically true if $k=1$. Then $v$ is odd and $v+d$ even. For any odd prime $q$ of one of these four integers, set $\sigma_q=2^A Q^{-d}\bmod q$. This is a sign, since $R/W\equiv1\bmod q$. It is the same on both sides. The retained rises at each position get opposite signs by [PR 123, proof §1](../gap-saturation/PROOF.md), since inverting the ratio of square roots preserves either sign.

Take $t=1$ for $C,D$ and $t=2$ for $E,F$. Then $W/t\equiv k$ and $H/t\equiv \sigma_q k$ modulo $q$. Since $H=2^{A+1}3^GQ^{v+d}$,
$$
(2/q)^{A+1-\nu_2(t)}(3/q)=(\sigma_q k/q)
$$
in Legendre symbols. For $V=C,D,E,F$ let $b_V^\pm$ be the parity of the sum of exponents in $V$ of primes $q\equiv3\bmod4$ with the indicated sign. Multiplying gives Jacobi symbols
$$
(-1)^{b_V^-}=(2/V)^{A+1-\nu_2(t)}(3/V)(k/V),\qquad
(-1)^{b_V^++b_V^-}=(-1/V).
$$
Use $(3/V)=(-1/V)(V/3)$ and $C,D,F\equiv-k\bmod3$, $E\equiv(-k)(-1)^s\bmod3$. Define $\omega\in\{0,1\}$ by $(-1)^\omega=(-1)^s(2/E)^A$. The resulting pairs $(b_V^+,b_V^-)$ are

| $k$ | $C$ | $D$ | $E$ | $F$ |
|---|---|---|---|---|
| $+1$ | $(1,1)$ | $(1,0)$ | $(1-\omega,\omega)$ | $(1,0)$ |
| $-1$ | $(1,0)$ | $(0,0)$ | $(\omega,\omega)$ | $(0,0)$ |

A pair $(1,1)$ requires **two distinct primes** $3\bmod4$ with odd exponent and opposite signs. At most one can be the fall. For $W=m$ this proves the center assertion when $k=1$, and the corresponding assertion at $h$ when $k=-1$ and $\omega=1$. In the three-exact-one-excess table, the sole exceptional rise and the fall there must both be $3\bmod4$ with odd upper exponents and opposite signs. For $W=n$ the same two-prime test concerns **lower** exponents.

## 3. Even $L$

Here $k=-1$ and both $W,R$ are six times squares. In particular $3^GQ^L\equiv3\bmod8$, so $s=2$ and $E\equiv1\bmod4$ forces $3^GQ^L\equiv3\bmod16$. Every odd prime at $h$ has $(-3/q)=1$, hence is $1\bmod3$. Every center prime has $(-6/q)=1$, hence lies in $1,5,7,11\bmod24$.

By [PR 115](../gap-escape/PARITY.md), $N,M$ are equal modulo 5 and are $2$ or $-2$ there. Thus $W/2$ is 1 or 3 modulo 5. It is a nonsquare, hence 3. If $4\mid L$ then $G\equiv1\bmod4$. If $L\equiv2\bmod4$, the two conditions modulo 16 and 5 give
$$
(2/Q)=(Q/5)=(-1)^{(G-1)/2}.
$$
Finally 7 is absent for sufficiently large $M$. The only nonzero residues of six times a square modulo 7 are $3,5,6$. The last two would put 7 in a neighboring position. Consequently $N\equiv M\equiv4\bmod7$.

## 4. Checks

Run `python3 gap-odd/check.py` from the repository root and compare [the log](check.log). These finite checks cover sign arithmetic, residue filters, lattice identities and numerical margins. They cannot certify the asymptotic arguments. The proof depends on the earlier results linked above and in the two companion notes.
