# A one-sided exclusion with no height bound on the other center

**Proposed theorem.** Let $C,C'\ge3$ be distinct integers with equal prime supports at corresponding positions of their triples $(C-1,C,C+1)$ and $(C'-1,C',C'+1)$. For any pair $l,l+h$ in the first triple, $h=1,2$, put
$$
D=\operatorname{sf}(l(l+h)),\qquad u=(2l+h)/h,
$$
where $\operatorname{sf}$ keeps primes of odd exponent. If $u$ is the least first coordinate greater than one of an integer solution of $u^2-Dv^2=1$, then **$D>1024$**. In particular this holds when the associated unit has index one in the full quadratic integer ring. The first center can be either the smaller or the larger one. There is no condition on the other center's size, fields or indices.

## 1. A fixed pair field determines at most one center

We use the elementary support argument underlying Størmer's method. We have $u^2-1=4l(l+h)/h^2$, and $D>1$ since $l(l+h)$ lies strictly between consecutive squares. Thus $u$ is the first coordinate of a positive integral Pell solution. The prime support of $u^2-1$ is exactly the union of the two entry supports, as an adjacent pair already includes 2. At fixed shifts, $u$ determines the center.

In $\mathbb Z[\sqrt D]$ let $\epsilon>1$ be the least positive solution of norm one greater than one at the indicated real embedding, and put $u_t=(\epsilon^t+\epsilon^{-t})/2$. Every positive solution is such a power, by division by the power leaving a unit in $[1,\epsilon)$. For an odd prime $p$, choose a square root of $D$ in $\mathbb F_{p^2}$ and reduce $\epsilon$ there. Then $p\mid u_t^2-1$ exactly when $\epsilon^{2t}=1$ in the residue field. This works also at $p\mid D$. Hence such indices are the multiples of the first one. For $p=2$ the same conclusion follows from $u_0=1$, $u_{t+1}=2u_1u_t-u_{t-1}$.

If $u_a^2-1$ and $u_b^2-1$ have identical support, then $u_g^2-1$ has that support too for $g=\gcd(a,b)$. If $a\ne b$, take a prime $q$ dividing one of $a/g,b/g$. Then $u_{qg}^2-1$ still has this support, which is impossible. Indeed write $x=u_g\ge2$ and let $T_j$ denote the Chebyshev polynomial with $T_j((z+z^{-1})/2)=(z^j+z^{-j})/2$. For $q=2$ the ratio $(T_2(x)^2-1)/(x^2-1)=4x^2$ introduces a new prime. For odd $q$ the geometric sum gives
$$
T_q(x)-1=(x-1)W_q(x)^2,\quad T_q(x)+1=(x+1)W_q(-x)^2,\quad
W_q(X)=1+2\sum_{j=1}^{(q-1)/2}T_j(X).
$$
Both $W$ values are odd, coprime since their squares divide numbers differing by 2, and of absolute value greater than one since $T_q(x)>x$. Any prime of either value dividing $x^2-1$ must equal $q$, by $W_q(1)=q$, $W_q(-1)=\pm1$. This contradicts coprimality. Thus $a=b$. In a distinct matching triple at least two individual entry squarefree parts must therefore change.

## 2. Enumerating just the first center

The [checker](lower.py) takes every squarefree $2\le D\le1024$ and computes the least integer solution from successive continued fraction convergents of $\sqrt D$. Every positive solution gives a reduced fraction $u/v$ with error $1/(v^2(u/v+\sqrt D))<1/(2v^2)$, hence a convergent by Legendre's criterion. The code tests the norm at every step. For each least $u$ it includes $C=u$ and, for odd $u$, also $(u-1)/2,(u+1)/2$, keeping all distinct centers at least 3. This covers the theorem. A smaller unit in the integer subring would also be a smaller totally positive unit in the full integer ring.

The [factor table](lower_primes.txt) is untrusted input. It was prepared with SymPy factorization. The checker verifies each listed prime $p$ in increasing order starting with 2. It factors $p-1$ completely over the preceding primes. For every $q\mid p-1$ prime it finds a base $a$ with $a^{p-1}\equiv1\bmod p$ and $\gcd(a^{(p-1)/q}-1,p)=1$. For any prime divisor $r$ of $p$ these tests force $q^{\nu_q(p-1)}\mid r-1$ by the order of $a$ modulo $r$, hence $p-1\mid r-1$ and $r=p$. Factoring the listed entries must also leave cofactor one.

## 3. Constraints on the other center

For each known entry $n=C+j$ enumerate every prospective squarefree part $d$ of $C'+j$ supported on its primes. At any odd prime $p$ in another position, $C'+j\equiv n\bmod p$, so $nd$ must be a nonzero square modulo $p$. These Legendre tests are implemented as binary equations on the exponent parity changes and checked directly on each surviving choice. Form the triples of choices and require at least two changes by §1.

For each modulus $L$ in the code and each shift, start with the residue of
$$
\prod_{p\mid n,\ p\mid d}p\ \prod_{p\mid n,\ p\nmid d}p^2
$$
and close under multiplication by $p^2$ for all $p\mid n$. This includes precisely the possible residues with those primes and parities, because the exponents are positive. Each multiplier can be processed in turn to closure since they commute, even for nonunits. The three resulting sets must contain $b-1,b,b+1$ respectively for a common $b$ modulo $L$.

Finally each surviving tuple specifies the prospective pair field $D'$ for each pair, the squarefree part of the product of its two choices. Choose a pair minimizing $D'$, and compute its least integral Pell solution. Write $R=u^2-1$ for the **known** pair. If a partner exists, its Pell index $a$ in the integer subring must satisfy $\operatorname{rad}(u_a^2-1)=\operatorname{rad}(R)$, now using the sequence for $D'$. For any prime $p\mid R$ the first positive $t$ with $p\mid u_t^2-1$ divides $a$ by §1. So every prime of $u_t^2-1$ must divide $R$. The same condition holds at $t=1$ unconditionally, recorded as $p=1$ in the log. Repeated division by the gcd with $R$ tests this exactly. The search for a witness tries only $t\le64$ and raises an error if no witness is found. This places **no upper bound** on $a$.

## 4. Reproduction

Run in this directory using Python 3.9 or later and the standard library.

```sh
python3 lower.py | diff -u lower.log -
```

The [transcript](lower.log) records 623 fields and 1,348 distinct centers. There are 4,398 tuples after the Legendre tests, 1,046 after requiring two changes, and 12 at ten centers after the modular tests. Every last tuple has a Pell obstruction with $t\le41$. No asymptotic estimate or conjecture enters the exclusion.
