# The fourth-power-free class: closing the gap left in erdos850-criterion

Mateo Cebrian Fraile · 22 December 2026 · Partial result, building on J. Alejandro Arana's [erdos850-criterion](https://github.com/aranaalejandro/erdos850-criterion) (commit `c134372`)

Write $R(n)=\operatorname{rad}(n(n+1)(n+2))$.

**Theorem.** If $n$, $n+1$, $n+2$ are all fourth-power-free, then $R(n)>n$.

Arana proves this (his Theorem 2) when $n$ is odd or $n\equiv2,4\pmod 8$. He records the residues $n\equiv0,6\pmod8$ as an open gap (H1 in his `LEMMAS.md`): the termwise bound $\operatorname{rad}(m)\ge m^{1/3}$ loses a factor $2^{1/3}$ there. We close the gap with an elementary refinement of that bound and the fact that two positive cubes never differ by 1.

**Corollary (for Erdős #850).** In any pair $x<y$ with $\operatorname{rad}(x+i)=\operatorname{rad}(y+i)$ for $i=0,1,2$, some $y+i$ is divisible by $p^4$ for a prime $p$. This holds for every $y$, with no residue condition. The set of $n$ with $n,n+1,n+2$ fourth-power-free has natural density $\prod_p(1-3/p^4)=0.7773734\ldots$ (Arana's computation of $\mathbb P(A)$); his Theorem 2 covers density $0.6577775\ldots$ of it.

*Proof of the corollary.* Each prime of $y+i$ divides $x+i$, hence $y-x$. So $R(y)\mid y-x$ and $R(y)\le y-x<y$. This reduction is Arana's criterion (2). Apply the theorem to $n=y$.

## Proof

**Refined radical bound.** Let $m\ge1$ be fourth-power-free and write $m=ab^2c^3$ with $a,b,c$ squarefree and pairwise coprime (the primes with exponent 1, 2, 3). Then $\operatorname{rad}(m)=abc$, and

$$\operatorname{rad}(m)^3=m\cdot a^2b .$$

So $\operatorname{rad}(m)\ge m^{1/3}$, with equality exactly when $m$ is a perfect cube.

**Odd $n$, and $n\equiv2,4\pmod8$.** These are Arana's cases, using $\operatorname{rad}(m)\ge m^{1/3}$. For odd $n$, the three terms are pairwise coprime, so $R(n)^3\ge n(n+1)(n+2)>n^3$.

**Even $n$.** Put $n=2u$. Exactly one of $u,u+1$ is even, so $\operatorname{rad}(2u)\operatorname{rad}(2u+2)=2\operatorname{rad}(u)\operatorname{rad}(u+1)$ (Arana's Lemma B), and

$$R(n)=\operatorname{rad}(u)\operatorname{rad}(u+1)\operatorname{rad}(2u+1).$$

*Case $n\equiv0\pmod8$.* Since $16\nmid n$, $v_2(n)=3$, so $u=4w$ with $w$ odd. The numbers $w$, $u+1$, $2u+1$ are pairwise coprime divisors of $n,n+1,n+2$, hence fourth-power-free, and $\operatorname{rad}(u)=2\operatorname{rad}(w)$. Let $K$ be the product of the three factors $a^2b$. The refined bound gives

$$R(n)^3=8\,K\,w(u+1)(2u+1)=2K\,u(u+1)(2u+1).$$

If $K=1$ then $w$ and $2u+1=8w+1$ are both cubes, say $w=s^3$ and $8w+1=r^3$. Then $r^3-(2s)^3=1$ with $s\ge1$, which is impossible because two positive cubes never differ by 1. So $K\ge2$, and

$$R(n)^3\ge4u(u+1)(2u+1)>8u^3=n^3 .$$

*Case $n\equiv6\pmod8$.* Here $u$ is odd and $8\mid n+2=2(u+1)$, while $16\nmid n+2$. So $u+1=4w$ with $w$ odd, and $\operatorname{rad}(u+1)=2\operatorname{rad}(w)$. Now $u$, $w$, $2u+1$ are pairwise coprime and fourth-power-free. With $K$ defined from these three numbers,

$$R(n)^3=8\,K\,u\,w(2u+1)=2K\,u(u+1)(2u+1).$$

If $K=1$ then $w=s^3$ and $2u+1=8w-1=r^3$, so $(2s)^3-r^3=1$ with $s\ge1$, again impossible. So $K\ge2$ and $R(n)^3>n^3$ as before. $\square$

## Remarks and checks

* Only two inputs are used: the identity $\operatorname{rad}(m)^3=m\,a^2b$, and the fact that consecutive positive integers are never both cubes (they would satisfy $r^3-s^3=1$ with $r>s\ge1$, but then $r^3-s^3\ge 3s^2+3s+1>1$).
* `fourth_power_free_check.py` verifies, for all $n\le10^6$ in the class, that $R(n)>n$, the factorisation of $R(n)$ in the two new cases, the identity $\operatorname{rad}(m)^3=m\,a^2b$ for every piece, and $K\ge2$. The smallest $K$ observed is 75. Log: [fourth_power_free_check.log](fourth_power_free_check.log). Arana's exact scan, which we reproduced independently (see [PARTNER_HEIGHT_SCAN.md](PARTNER_HEIGHT_SCAN.md)), also shows no exception through $10^{10}$. These checks are controls; the proof does not rely on them.
* What stays open: Arana's observation H3, that $R(n)\ge n$ when exactly one prime fourth power divides some $n+i$. It cannot follow from radical bounds alone. For example $n=2^{40}-1$ has $\operatorname{rad}(n+1)=2$, so any argument there must use the arithmetic of the other two coordinates.
* On 25 December 2026 every case of the proof (odd n; n≡2,4 mod 8 via Arana's bound; n≡0,6 mod 8 via the refined bound) was rederived line by line from scratch, including the two radical factorisations, R(n)^3 = 2K·u(u+1)(2u+1), and the bounds K≥2 ⇒ R(n)^3 ≥ 4u(u+1)(2u+1) > n^3. No error was found. This was one author's re-reading, not an independent review.
* We have not searched the literature for this specific statement. No priority is claimed. Adversarial AI review was not run before this write-up; human review is pending.
