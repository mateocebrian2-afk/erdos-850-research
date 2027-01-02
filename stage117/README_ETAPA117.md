# Stage 117 — A finite test for every fixed prime set

Partial results on [Erdős #850](https://www.erdosproblems.com/850). A match consists of $0<x<y$ with the same prime divisors at $x+i$ and $y+i$ separately for $i=0,1,2$.

**Main result.** Fix the reduced positive step $u/v$ and any finite set of primes containing the internal primes. A single explicit modulus decides whether the simultaneous necessary tests of Stage 114 pass at *every* depth on that set. This includes arbitrary powers of the internal primes. [Stage 116](../stage116/README_ETAPA116.md) had left the internal depth unbounded.

**Application.** There are infinite families excluded by combining 47 and 139 with primes of $u$, even with arbitrarily many prime factors in each of $u,v,|u-v|,2u+v$. This uses a structured choice of residues. See [the general construction](LOCK117.md) and [the simpler two-factor case](FAMILY117.md). The exclusion criteria and two concrete examples are checked in Lean. Infinitude uses a theorem on primes in linear forms outside Lean.

**Remaining problem.** A passing test is a necessary condition. We have no proof that every fixed triple of internal primes can be obstructed, or that all remaining bounded integer candidates can be excluded uniformly. No solution of the general problem is claimed.

## Setup

Write

$$
 \frac uv=\frac{y-x}{x(x+1)(x+2)},\qquad D=|u-v|,\qquad E=2u+v,\qquad P=uvDE.
$$

Assume $u,v>0$, $\gcd(u,v)=1$ and $u\ne v$ as in [Stage 114](../stage114/README_ETAPA114.md). For $z\ge0$ put

$$
 Z_i(z)=u\prod_{0\le j\le 2,\ j\ne i}(z+j)+v,\qquad
 c_i=\gcd(Z_i,v),\qquad T_i=Z_i/c_i,\qquad (B_0,B_1,B_2)=(E,D,E).
$$

For $P\mid M$ and $M>0$, write $L(M)$ when some $z$ passes [layer114](../stage114/Layer114.lean).

* $v\mid z(z+1)(z+2)$. Write $w=z+uz(z+1)(z+2)/v$.
* For each row $i$ there exists $n_i>0$ with all its prime factors dividing $B_i$ and $n_i\equiv T_i\bmod M$. This equivalent description is [exactScreen114](../stage114/Reduce114.lean).
* The three $\gcd(T_i,M)$ exceed one and are pairwise coprime. For each prime $p\mid M$, $p\mid z+i$ exactly when $p\mid w+i$.

It suffices to test $0\le z<vM$. Positive supported representatives can be searched for by closing the residue 1 under multiplication by the primes of the base in the finite residue monoid. The tests need not be computationally small.

An **anchor triple** consists of distinct primes $q_i\mid B_i$. Write $L_f(M)$ for the same test requiring in addition $q_i^{\nu_{q_i}(M)}\mid T_i$ for each row, where $f=(q_0,q_1,q_2)$.

## The finite bound

Let $A>0$ be a multiple of $P$. Write $A_{p'}=A/p^{\nu_p(A)}$. Choose any positive integer $b$ satisfying

$$
 2^b>v+4u(u+v),\qquad
 b\ge \nu_p\left(q^{2(p-1)\varphi(A_{p'})}-1\right)
 \quad(p\mid A,\ q\mid P,\ p\ne q,\ p,q\ \text{prime}).
$$

[Depth117](Depth117.lean) gives an explicit choice by taking the maximum of the bit length and the valuations. For efficient evaluation, elementary lifting of the exponent gives the valuation as

$$
 \nu_p(q^{2(p-1)}-1)+\sum_{\substack{r\mid A,\ r\ne p\\ r\ \mathrm{prime}}}\nu_p(r-1).
$$

The formula also holds at 2 since $q$ is then odd and $q^2\equiv1\bmod8$. This computational shortcut is outside Lean. Either formula can be evaluated by modular powers.

For $C=P$ or $A$, define

$$
\begin{aligned}
 L&=vC^{4b}, & R&=L^2+3uL+4uv+L+1,\\
 T&=2vR, & H&=T+uT(T+1)(T+2)+2,\\
 K(C)&=\max(4b,\lfloor\log_2(R+H)\rfloor+3).
\end{aligned}
$$

The following statements are proved in Lean. In the first two, $N$ ranges over all positive multiples of $P$ whose prime factors divide $A$. The same $b$ for $A$ is used in each formula.

| Result | Equivalent tests |
|---|---|
| [finiteRoot117](Grow117.lean) | For a fixed triple, $L_f(N)$ for every $N$ iff $L_f(A^{4b})$. |
| [finite117](Finite117.lean) and [main117](Main117.lean) | $L(N)$ for every $N$ iff $L(A^{K(A)})$. The latter theorem includes the finite range for $z$. |
| [mixed117](Mixed117.lean) | If $A=PW$ with $\gcd(P,W)=1$, the same condition is equivalent to $L(P^{K(P)}W^{4b})$. |
| [decision117](Decision117.lean) | For this $A=PW$, one can instead test all anchor triples at $A^{4b}$ and check the bounded match alternative below. |
| [global117](Main117.lean) | Passing every layer globally is equivalent to one finite test for each positive $W$ coprime to $P$. Only the choice of exterior support remains unbounded for a fixed step. |

The bounded alternative is a genuine match at the given step with $ux(x+1)+v\le vP^{4b}$ and some reduced numerator $(y+i)/\gcd(x+i,y+i)$ dividing $P^{4b}$. This is a finite search since $y$ is determined by $x$. Either alternative suffices and they need not be disjoint.

For example, the step $(16777217,1)$ with $W=47\cdot139$ gives $b=51$, $4b=204$, $K(P)=89382$ and $K(PW)=104894$. The much smaller obstruction already known at $6533P$ illustrates why these uniform bounds should be used as guarantees. The first failure can occur far earlier.

## Proof of stabilization

1. **Reduce to a triple or a match.** Apply [branch116](../stage116/Branch116.lean) with sufficient internal precision. If a representative is small, rigidity gives a genuine match. Otherwise, each row has a prime whose full power in the lower modulus divides its target. The pairwise coprimality condition makes these primes distinct. In the mixed version the lower internal modulus is $P^{4b}$. The powers of its primes remain unchanged on multiplying by $W^{4b}$. The bounded alternative follows from [tight116](../stage116/Tight116.lean), since each actual reduced numerator is supported on $P$.

2. **Raise one prime power.** Suppose $M=Lp^d$ with $p\nmid L$, $d\ge4b$, all factors supported on $A$, $P\mid M$, and the fixed triple works. At most one row can satisfy $p^{3b}\mid T_i$. If none does, keep $z$. Otherwise move to $z'\equiv z\bmod vLp^b$ with $p^{d+1}\mid T_i(z')$. The discriminants are $u(u-4v)$ and $4u(u-v)$. They have nonzero absolute value less than $2^b$. Indeed $u=4v$ would force $v=1,E=9$ and leave no two distinct endpoint anchors. At a root modulo $p^m$ for $m\ge3b$ the derivative has valuation $a<b$. The identity relating derivative and discriminant proves this even at 2. A shift by $p^{m-a}(v/p^{\nu_p(v)})Ls$ kills the next digit by a linear equation for $s\bmod p$. The quadratic remainder vanishes at that precision. Iterate with extra precision to cover the denominator $c_i\le v$. See [StepAnchor117](StepAnchor117.lean), [HenselAnchor117](HenselAnchor117.lean) and [ShiftAnchor117](ShiftAnchor117.lean).

3. **Correct all representatives.** In the high row $p\mid B_i$, so increasing the exponent of $p$ by a large multiple of $\varphi(L)$ preserves the old value modulo $L$ and forces zero modulo $p^{d+1}$. In any lower row let $e=\nu_p(n_i)<3b$. Its anchor $q_i\ne p$. When $e>0$ the lower residue was left unchanged, by disjointness. When $e=0$ it agrees to depth $b$. Thus after removing the factor $p^e$, the desired unit and the old unit agree modulo $p^b$. Multiply the representative by powers of

$$
 \left(q_i^{2(p-1)\varphi(A_{p'})}\right)^{A_{p'}^L}.
$$

The inner base differs from 1 to an exact depth between 1 and $b$, at least 2 when $p=2$. The outer exponent is prime to $p$. The digit lemma therefore supplies any required higher digits. This multiplier preserves the value modulo the part of $L$ away from $q_i$ by Euler's theorem, and the entire $q_i$-part already divides the representative. See [Neutral117](Neutral117.lean), [Correct117](Correct117.lean) and [Row117](Row117.lean).

4. **Reassemble the layer.** The new residue preserves the old zero patterns and the same three anchor primes. [Advance117](Advance117.lean) proves $L_f(Lp^{d+1})$. Repeatedly raise the prime powers from $A^{4b}$ to $A^{4b}N$ and then project to $N$. The argument is existential. It does not assert that every passing residue lifts unchanged.

## Finding an obstructing set

For a fixed triple let persistence on $A$ mean $L_f(N)$ for every allowed $N$ on $A$. If some $W$ destroys persistence on $PW$, take a least such positive multiplier. It may be 1. [Minimal117](Minimal117.lean) shows that removing any prime $p\mid W$ restores persistence on $A=P(W/p)$ and $p\nmid A$. In particular $W$ is squarefree and coprime to $P$.

Call $p$ regular here if $p\nmid\varphi(A)$ and $q_i^{p-1}\not\equiv1\bmod p^2$ for all three anchors. Take $b$ for $Ap$ and $M=A^{4b}$. By [regularTest117](Mixed117.lean), persistence on $Ap$ is equivalent to $L_f(Mp)$. For such a prime of the least obstruction some triple of nonzero cosets of

$$
 H_i=\langle q_i^{\varphi(M/q_i^{\nu_{q_i}(M)})}\bmod p\rangle
$$

cannot be hit simultaneously by $Z_0,Z_1,Z_2$ at a common residue. Otherwise [adjoin117](Adjoin117.lean) would restore persistence. If $p\nmid u-4v$, the character-sum argument in [RANK117](RANK117.md) therefore requires the product of the subgroup indices to be at least $\sqrt p/6$. The Weil estimate there is outside Lean. In particular, simply adding arbitrarily large primes while keeping character orders bounded cannot force a contradiction by those character tests alone.

Two additional restrictions are formalized.

* For any fixed depth $h>0$, witnesses at multiples of $P^{2h}$ give at most four patterns of residues modulo the three anchor powers $q_i^h$, relative to a witness at $P^{2h}$. Only two are needed if neither endpoint anchor is 3. If the triple works at every modulus, a common pattern at this $h$ works for all moduli. See [FourAnchor117](FourAnchor117.lean).
* For a common prime character order $\ell$ at $t$ exterior primes and a fixed internal residue, the nonempty linear fiber satisfies at least $3t+r-|S|$ independent equations, where $S$ is the union of active prime supports and $r$ the internal rank. [RANK117](RANK117.md) explains the exact count and why a count alone does not exclude the quadratic rows.

**Next target.** For a given step and anchor triple, use the internal residue patterns and the order restriction to force a missing triple of cosets that is actually required by every surviving internal witness. The mere existence of some missing coset triple is necessary at regular primes of a minimal obstruction and is insufficient for this conclusion.

## Verification

Use Lean 4.24.0, leanc, Mathlib v4.24.0 and its packages on LEAN_PATH, and Python 3.10+.

~~~sh
python3 verify117.py
python3 check117.py
~~~

The [verifier](verify117.py) traces 421 earlier modules and 50 new ones. The [recorded run](verification.log) used --prebuilt for earlier dependencies, rebuilt the 50 new modules in isolation and checked all 81 public theorem signatures and axiom reports. Only propext, Classical.choice and Quot.sound, or subsets, occurred. The [independent checks](check117.log) include the finite tables, bounds, certificates for the larger example and simultaneous target lifts for both families at each separate projection through depth ten. They provide no premises to Lean.
