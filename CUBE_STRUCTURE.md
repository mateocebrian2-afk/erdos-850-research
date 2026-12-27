# Two near-powerful members in the larger triple

27 December 2026 · Erdős #850 · Elementary structural result, with notes on routes that do not close the problem

Write $R(n)=\operatorname{rad}(n(n+1)(n+2))$. For a pair $x<y$ we have $R(y)\le y-x<y$ ([PARTNER_HEIGHT_SCAN.md](PARTNER_HEIGHT_SCAN.md), Section 1). This note asks what $R(n)<n$ forces on $n,n+1,n+2$. By [PARTNER_HEIGHT_1E18.md](PARTNER_HEIGHT_1E18.md) no such $n$ exists below the computed bound, so everything here concerns hypothetical larger $n$.

## 1. Statement

Let $n\ge1$ with $R(n)<n$. Order the radicals of the three members, $\rho_a\le\rho_b\le\rho_c$, where $\rho_j=\operatorname{rad}(m_j)$ and $\{m_a,m_b,m_c\}=\{n,n+1,n+2\}$.

**Theorem.**
1. $\rho_a^3<2m_a$, $\rho_a\rho_b^2<2m_b$ and $\rho_a\rho_b<(2n)^{2/3}$.
2. $m_a$ is a perfect cube or is divisible by $p^4$ for some prime $p$.
3. $m_b$ is divisible by $p^3$ for some prime $p$. More precisely, if $m_b=\alpha\beta^2\gamma^3\delta$ with $\alpha,\beta,\gamma$ squarefree and pairwise coprime and $\delta$ collecting the primes of exponent at least four, then $\delta>1$ or $\gamma>\rho_a\alpha/2$.
4. The two members $m_a,m_b$ differ by 1 or 2. Divide $\min(m_a,m_b)$, $|m_a-m_b|$ and $\max(m_a,m_b)$ by their gcd, which is 1 or 2. The result is a coprime abc triple with $c\ge n/2$ and radical at most $2\rho_a\rho_b<2(2n)^{2/3}$.

For an Erdős #850 pair all four statements hold with $n=y$. With [FOURTH_POWER_FREE_THEOREM.md](FOURTH_POWER_FREE_THEOREM.md), some member of $\{y,y+1,y+2\}$ is divisible by a fourth power, and by item 3 a second member is divisible by a cube.

## 2. Proof

Only $n$ and $n+2$ can share a prime, and only 2. Hence $\rho_a\rho_b\rho_c=gR(n)$ with $g\in\{1,2\}$, so $\rho_a\rho_b\rho_c<2n$.

1. $\rho_a^3\le\rho_a\rho_b\rho_c<2n\le2m_a$, and likewise $\rho_a\rho_b^2\le\rho_a\rho_b\rho_c<2n\le2m_b$. Multiplying, $(\rho_a\rho_b)^2=\rho_a\cdot\rho_a\rho_b^2<(2n)^{1/3}\cdot2n$.
2. Write $\kappa(m)=\operatorname{rad}(m)^3/m=\prod_{p^e\parallel m}p^{3-e}$. If every exponent of $m_a$ is at most 3, every factor is at least 1, so $\kappa(m_a)\ge1$. Item 1 gives $\kappa(m_a)<2$. A product of integers $p^{3-e}\ge1$ that is below 2 has every factor equal to 1. So every exponent is 3.
3. With the notation of the statement and $\delta=1$, $\rho_b^2/m_b=\alpha/\gamma$. Item 1 gives $\rho_a\alpha/\gamma<2$, that is $\gamma>\rho_a\alpha/2$. Now $\rho_a\ge2$, because $m_a\ge2$ (as $n\ge1$ and $m_a=1$ would force $n=1$, where $R(1)=6$). So $\gamma>\alpha\ge1$, hence $\gamma>1$.
4. The radical of $m_am_b|m_a-m_b|$ divides $2\rho_a\rho_b$, and dividing by the gcd does not increase it. ∎

## 3. Size of the abc triple in item 4

Its quality $\log c/\log\operatorname{rad}$ is more than
$$
\frac{\log(n/2)}{\log2+\tfrac23\log(2n)}.
$$
At $n=4\cdot10^{18}$ this exceeds $1.41$, and it tends to $3/2$. In words, any #850 pair contains, in its larger triple, an abc triple with $b\in\{1,2\}$, $c\ge2\cdot10^{18}$ and quality above $1.41$. There is no complete list of abc triples at this height, so this is not an exclusion.

## 4. Routes that were tried and do not close the problem

These are recorded so that they are not repeated without a new ingredient.

* **Two triples, one radical.** At the position of item 2 we have $x+a=\rho_a u$ and $y+a=\rho_a v$ with $u<v$ both $\rho_a$-units and $v-u=(y-x)/\rho_a>\rho_a^2/2$. Nothing forces $x+a$ to be a near cube: the inequality $\rho_a^3<2(y-x)$ is relative to the difference, not to $x$. The structure above is a property of the larger triple only.
* **S-unit equations.** Item 4 is an equation $\rho_bv'-\rho_av=\pm1,\pm2$ in units of the primes of $\rho_a\rho_b$. Baker-type bounds for it grow exponentially in the number of primes, which can be as large as $\log n/\log\log n$. They do not bound $n$.
* **Pell and regulators.** For two adjacent positions, $Z=2(y+i)+1$ is the fundamental solution of $X^2-(\rho^2/D)W^2=1$ by Størmer's theorem, as in [SMALLER_START_BOUND.md](SMALLER_START_BOUND.md). With item 1 the parameter is about $y^{4/3}/D$ while the fundamental unit is about $4y$. Small regulators of this kind are not contradictory, since class numbers can be large.
* **The perfect-cube case of item 2.** If $m_a=c^3$, the neighbour $c^3\pm1=(c\pm1)(c^2\mp c+1)$ must satisfy $\operatorname{rad}(c)\operatorname{rad}(c^3\pm1)^2<2c^3$. Pell families such as $c^2-c+1=3t^2$ make both factors far from squarefree infinitely often, so this case does not reduce to a finite search.

All four routes stop at the same point. Excluding them needs a lower bound for radicals of the strength of abc with exponent below 2 and a usable constant ([EFFECTIVE_FINITENESS.md](EFFECTIVE_FINITENESS.md), Section 5).

## 5. Check

[check_cube_structure.py](check_cube_structure.py) checks items 1–4 in the general form for $R(n)<Cn$ (with $2$ replaced by $2C$ in item 1) on every $n\le10^6$ with $R(n)<20n$. It also checks the identity $\kappa(m)=\operatorname{rad}(m)^3/m$ and the quality bound at $n=4\cdot10^{18}$. The proof itself is the elementary argument above.

Claude (Anthropic, Claude Opus 5.5) developed this argument under Mateo Cebrián Fraile's direction. Independent human review is pending.
