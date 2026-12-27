# Erdős #850 | Exact simultaneous orders and a parity exclusion at the square endpoint

27 December 2026 · Proposed partial results for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed the arguments and implemented the checks. Independent mathematical review is pending.

## 1. Setting

Let $M>N\ge3$ be integers with $X_s=N+s$ and $Y_s=M+s$ having the same prime divisors at $s=-1,0,1$. Fix an endpoint $k=\pm1$ and write $e,f$ for the two other positions, **in either order**. Put
$$
n=X_k,\quad m=Y_k,\quad H=\sqrt{nm},\quad
g_s=\gcd(X_s,Y_s),\quad F_s=Y_s/\gcd(Y_s,X_s^2),\quad Z=F_eF_f .
$$
Assume $H$ integral, $Z\le M^{1/100}$, exactly eight distinct primes changing exponent, and at most nine primes in total. Assume the changing member $p$ of $S=\{2,3\}$ is selected **at $k$**, in either direction. The classification and terminology are recalled in [the proof, §1](PROOF.md). Write $u$ for the other member of $S$ and $Q>3$ for the opposite selected prime at $k$. Thus
$$
n=p^A u^G Q^B,\qquad m=p^C u^G Q^E,\qquad
A,B,C,E\ge1,\qquad G\ge0.
$$
All conclusions below are for sufficiently large $M$, with ineffective thresholds. We do **not** assume the table of three exact doublings and one excess from [PR 122](https://github.com/mateocebrian2-afk/erdos-850-research/pull/122).

## 2. A parity exclusion

**If $p=2$ and $G$ is even, including zero, necessarily**
$$
\boxed{k=-1,\qquad B,E\text{ even},\qquad B-E\equiv2\bmod4.}
$$
For one $t\in\{1,2\}$ both $n/t,m/t$ are squares. In particular **the endpoint divisible by four cannot switch** between the lower and upper triples in this case. This excludes both orientations considered in PR 122, ORDERS §4, and the entire branch of [PR 119, SWITCH](../gap-indices/SWITCH.md) at sufficiently large heights. If 2 is selected at $k$ and a switch does occur, 3 must occur there to a common **odd** exponent.

If $G=0$, one of the two squares just obtained is a fourth power. Also 3 has common exponent exactly one at the other distance $3-t$ from $k$. See [the deductions](CONSEQUENCES.md).

## 3. Four quantities modulo powers

Choose either ordering of $e,f$, put $t=|k-f|$, $\epsilon=e-f$, and consider
$$
U=n/t,\qquad T=H/t,\qquad X_e,\qquad Y_e.
$$

**For every odd prime $l\le97$ their valuation columns have rank four modulo $l$**, using all primes. In other words, $U^iT^j X_e^a Y_e^b$ can be a rational $l$-th power only when all four exponents are multiples of $l$.

For $l=2$ any nonzero relation modulo squares requires
$$
j=0\bmod2,\qquad k^i\epsilon^{a+b}=-1.
$$
Thus neither $H/t$ nor $nH/t^2$ can be a rational square. Both choices $t=1,2$ apply to the **same** match.

The result also rules out, at any fixed prime degree, a nontrivial root whose value reduces to $1$ or $-1$ at even one retained rising prime of $f$. This local form of the result in [PROOF §2](PROOF.md) is what makes the orders exact.

## 4. Simultaneous orders

Suppose for the chosen $f$ that the normalization removes all factors except $p,Q$, so
$$
U=p^{A_0}Q^B,\quad m/t=p^{C_0}Q^E,\qquad A_0,C_0\ge0.
$$
Write $J=|A_0E-BC_0|/2$. For both retained primes $q$ at $f$ use the group $\mathbb F_q^\times/\{\pm1\}$. Then
$$
\boxed{|\langle p,Q\rangle|=J,\qquad 2J\mid q-1.}
$$
No odd prime through 97 divides $J$. If also $V=X_e^2/Y_e=P^D$ for a prime $P$, $D>0$, then
$$
\boxed{\gcd(D,J)=1,\quad \operatorname{ord}(P)=D,\quad
|\langle p,Q,P\rangle|=JD,\quad 2JD\mid q-1.}
$$
These replace the index bounds 15 and 137 and the gcd bound 81 of PR 122. The [order proof](ORDERS.md) includes the case $V=p^\beta P^D$ with a possibly negative integer $\beta$, giving the same group size with a modified gcd condition.

In the single-excess case with pure $V$, both primes at $f$ see the same full orders, in particular $\ell^d\equiv1\bmod 2JD$ for the excess prime and any positive excess $d$. No assertion here requires a probability estimate for the occurrence of high prime-power divisibility.

## 5. Scope and reproduction

[Separate review clarifications](REVIEW.md) give the requested hand checks for the 792, 888 and 156 coordinates in the earlier notes and the conversion from heights to individual gcds.

These arguments do not resolve the general problem. They leave, in particular, the switch with an odd common exponent of 3 at $k$, other nonswitch configurations, and cases where the small prime is selected away from $k$.

Use Bash and Python 3.9 or later with assertions enabled in this directory.

~~~sh
set -eo pipefail
python3 check.py | diff -u check.log -
~~~

[The checker](check.py) covers exact margins, polynomial identities, parity cases, the finite-index argument on synthetic examples and the local dimension counts. It does not certify the use of the Subspace Theorem.
