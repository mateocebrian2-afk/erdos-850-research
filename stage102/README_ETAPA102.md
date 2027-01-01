# Stage 102 — Separation of multiplicities and perfect powers

Call $0<x<y$ a match if $x+i$ and $y+i$ have the same set of prime divisors for $i=0,1,2$. Write $\omega$ for the number of distinct prime divisors.

**General bound.** With any number of primes, the three [Stage 99](../stage99/README_ETAPA99.md) inequalities $L_i^2<24W_i$ for a match sharpen to

$$
 L_0^2\le4W_0,\qquad L_1^2\le4W_1,\qquad L_2^2\le2W_2.
$$

Here $L_i$ measures the size of the modulus supplied by the neighboring positions and $W_i$ measures the change in prime multiplicities. [Widths102.md](Widths102.md) gives the precise definitions, the proof by counting integer points and the consequence for finding a prime outside the gap. Lean verifies these bounds and the corresponding prime-existence tests at every positive integer precision.

**Perfect-power theorem.** Suppose a match has $x+1=Z^k$ and $y+1=W^\ell$ for integers $k,\ell>1$. Then

$$
 \omega(x(x+2))\ge5,\qquad
 \omega(x(x+1)(x+2))\ge 5+\omega(x+1)\ge7.
$$

There is no bound on the roots or the exponents. The exponents may be different, even coprime. The Lean proof of the endpoint and total prime counts in [Main102.lean](Main102.lean) uses only the match and power hypotheses. The intermediate bound follows by coprimality of the center with the product of the endpoints. This proof is independent of the two analytic inputs in [Stage 101](../stage101/README_ETAPA101.md) and of the separate computation below.

**Consequence for six primes.** If $\omega(x(x+1)(x+2))\le6$, at least one of the two centers is not a proper power. In particular, if $x+1=P^aQ^b$ and $y+1=P^cQ^d$ with positive exponents, then

$$
 \gcd(a,b)=1\quad\text{or}\quad\gcd(c,d)=1.
$$

This rules out two imprimitive exponent vectors even when their contents are coprime. It leaves open a single proper power against a primitive center and the case of two primitive centers. It does not settle [Erdős #850](https://www.erdosproblems.com/850).

## 1. Why five primes at the endpoints

We use the unconditional Stage 98 facts that [each position has at least two prime divisors](../stage98/GapIndependent98.lean) and [the entries at any fixed position are multiplicatively independent](../stage98/GapRank98.lean). In particular the roots $Z,W$ have identical prime supports, each has at least two distinct prime divisors and $Z\ne W$. The order of the roots need not be the order of the powers.

Take a prime divisor of each exponent separately and absorb the remaining factor into the corresponding root. Suppose the endpoints together use at most four primes. For odd $x$ they are coprime, so each uses exactly two primes. For even $x$ they share just 2, so at least one uses exactly two. This reduction is [fourShape102](Root102.lean). The four prime-exponent combinations are assembled in [Assemble102.lean](Assemble102.lean).

Two elementary results used below are [squareIndex98](../stage98/GapPower98.lean) and [plusBound98](../stage98/GapPlus98.lean). For $z>1$ and $0<i<j$, containment of the prime support of $z^j-1$ in that of $z^i-1$ forces $j=2i$. For $s>1$, containment of the support of $z^s+1$ in that of $z^2-1$ forces $s=2$ or $(z,s)=(2,3)$.

## 2. Odd starts, even roots

**Two squares.** Factor $Z^2-1=(Z-1)(Z+1)$ and similarly for $W$. Each factor has just one prime. If the primes stay on the same sides, the roots and their neighbors give a match with single-prime endpoints, impossible by Stage 98. If both sides are exchanged, put $z=Z-1,w=W-1$. The [residue restriction](../stage96/Residue96.lean) gives $z\equiv w\bmod4$. Quadratic reciprocity applied to $(z,w)$ and $(z+2,w+2)$ contradicts the exchange. See [noSwap102](OddSquare102.lean), which itself works for any number of primes.

**Two odd prime exponents.** Each of $Z-1,Z+1,W-1,W+1$ has a single prime divisor. Indeed, each divides the corresponding endpoint, and the index bounds above show that the full power introduces another prime. The two minus factors cannot have the same prime. Otherwise $Z=p^a+1,W=p^b+1$, up to ordering with $a<b$. Reducing the indices by their gcd and applying the plus bound forces $b=2a$ for odd $p$. But an odd prime dividing $(p^{2a}+1)/2$ cannot divide $p^a+1$.

If the prime of $Z-1$ is absent from $W-1$, its multiplicative order for $W$ is $\ell$, so the prime is $1\bmod\ell$ and $Z\equiv2\bmod\ell$. For different primes on the plus sides the same argument with $-W$ gives $Z\equiv0\bmod\ell$. Thus the plus sides agree. This step uses the exponent on the **opposite** side, so it works for different exponents. See [OldPrime102.lean](OldPrime102.lean).

Order the roots as $Z<W$ and carry their exponents with them. Write $Z+1=p^a,W+1=p^b$. By the minus index bound $b=2a$, so $W=Z(Z+2)$. Every prime of $Z+2$ divides $Z$, hence $Z+2$ is a power of 2 divisible by 8. Also $3\nmid Z+1$, since $3^a+1$ is never divisible by 8. It follows that $Z-1\equiv5\bmod12$. The Jacobi symbol satisfies

$$
 \left(\frac{W}{Z-1}\right)=\left(\frac{3}{Z-1}\right)=-1.
$$

On the other hand $W^\ell\equiv1$ at every prime of $Z-1$, so the same symbol to the odd power $\ell$ is 1. This is the contradiction in [PlusRoot102.lean](PlusRoot102.lean).

**A square and an odd power.** Denote the odd power by $Z^k$ and the square by $W^2$ in either order. The primes of $Z+1$ divide $W^2+1$ and hence are $1\bmod4$, so $4\mid Z$. The single prime of $Z-1$ occurs in $W-1$ or $W+1$. The first case was excluded above. In the second write $Z-1=p^a,W+1=p^b$ and $r=p^{\gcd(a,b)}$. Then $r\equiv3\bmod4$, and every prime of $r-1$ divides both $W$ and $Z-2$, hence also 2. This forces $r=3$. Every prime of $Z$ divides $\gcd(p^{2a}-1,p^{2b}-1)=8$. But $Z\equiv4\bmod8$ and $Z>4$, impossible. See [MixedOddRoots102.lean](MixedOddRoots102.lean) and [MixedOdd102.lean](MixedOdd102.lean).

## 3. Even starts, odd roots

An odd root with at least two primes exceeds 9. If the exponent is odd, at any endpoint with two primes the corresponding root factor $Z\pm1$ must be a power of 2. Otherwise the factor would already contain both primes and contradict the index bounds. For a square the analogous conclusion holds at a two-prime left endpoint, since $Z-1$ and $Z+1$ share only 2.

Thus two odd exponents, two squares with a two-prime left endpoint, or a mixed pair with a two-prime left endpoint would give two distinct roots of the form $2^m\pm1$ with identical prime support. [centerForms102](EvenSquare102.lean) excludes this by applying the two index bounds after gcd reduction. For two squares the right endpoint must have at least three primes, since both starts are divisible by 4 and [twoOdd98](../stage98/GapHalf98.lean) then forces two odd primes there. See also [EvenPower102.lean](EvenPower102.lean).

The remaining mixed case has $Z^2,W^k$ as centers, $k>1$ odd and just two primes on the right. Then
$$
 W=2^m-1,\qquad Z^2+1=2p^a,\qquad W^k+1=2^m p^b.
$$
Here $m\ge3$. At any prime of $W$, which also divides $Z$, one has $2p^a\equiv p^b\equiv1$, giving $2^b\equiv1$. The support of $2^m-1$ is contained in that of $2^b-1$. With $g=\gcd(m,b)$, the minus index bound forces $g=m$ or $m=2g$. The latter would require every prime of $2^g+1$ to divide $2^g-1$, impossible. Thus $m\mid b$ and we get $N^m=W^k+1$.

**Elementary auxiliary theorem** ([mersenneMixed102](MixedEven102.lean)). For all $m,k>1$ there is no natural $N$ satisfying $N^m=(2^m-1)^k+1$.

* If $k\le m$, then $(2^k-1)^m\le(2^m-1)^k<N^m<(2^k)^m$, impossible.
* If $k>m$, let $r$ be the smallest prime of $m$. Then $r\nmid W$ by Fermat and $\gcd(r-1,m)=1$ for odd $r$, and by parity for $r=2$. With $T=N^{m/r}$, the factors of $(T-1)(1+T+\cdots+T^{r-1})=W^k$ are coprime. A common prime would have to equal $r$. Therefore $T=C^k+1$ for some $C>0$. Now $(C^r)^k<W^k=(C^k+1)^r-1<(C^r+1)^k$, again impossible.

The two comparisons follow by expanding the exponent difference, as in the lemmas `smaller102` and `larger102` of that file. This argument needs no general theorem about consecutive perfect powers.

## 4. Six primes and the determinant

[Shape102.lean](Shape102.lean) and `minimalCenter102` take multiplicative independence as an explicit additional hypothesis. Under this hypothesis and exactly six primes, the center has exactly two primes, and its exponent vectors are nonproportional. At odd starts each endpoint uses two odd primes. At even starts one endpoint uses one odd prime and the other uses two. This stronger distribution statement can be combined with [Stage 101](../stage101/README_ETAPA101.md), with the external inputs specified there. The power theorem above needs no such assumption.

For odd starts write the centers as $2^a C^b,2^c C^d$ with $C$ an odd prime, and the right entries as $p^e q^f,p^g q^h$. If **both** $ad-bc$ and $eh-fg$ are odd, [paritySplit102](Parity102.lean) yields the following alternatives.

| Starts modulo 8 | Necessary conditions |
|---|---|
| Both 1 | $a=c=1$, $C\equiv1\bmod12$, $3\mid x+2$, $b<d$ and $x+1\mid y+1$ |
| Both 7 | $a,c\ge3$, $C=3$ and $p,q\equiv1\bmod8$ |

The proof uses the order of 2 at the left primes and simultaneous lifting at the right primes. [Center102.lean](Center102.lean) also shows that if $X=x+1=2^a3^b$ divides $y+1$ and the right entries have two bases $1<p<q$ with positive exponents, then $p<|eh-fg|$ and $X<|eh-fg|^3$.

**Separate computer-assisted proposition.** If $X<Y$ have exactly the primes 2 and 3, and $X\mid Y$ or $X<10^{26}$, the entries $X+\sigma,Y+\sigma$ cannot have the same support of exactly two primes for either fixed sign $\sigma=\pm1$. The [argument](Smooth102.md) combines Matveev's estimate with an [integer certificate](smooth102.py). It entails that in the second row of the table $X\ge10^{26}$ and one of the two center exponents must decrease. The calculation places no initial cutoff on $Y$. The estimate and the enumeration are outside Lean.

## 5. One parameter for the two endpoints

Choose the order of the centers so that $X=P^aQ^b$ has $\gcd(a,b)=1$, and write $Y=P^cQ^d$ and $D=|ad-bc|$. The primitive center can be the larger one. Let
$$
 M=\gcd(X^2-1,|Y-X|).
$$
Every prime of either endpoint divides $M$, since endpoint supports match. Both $X\equiv Y$ and $X^2\equiv1$ hold modulo $M$.

[generator102](Generator102.lean) gives nonnegative $u,v$ with $au-bv=1$ such that $G=P^v Q^u$ satisfies
$$
 PG^b=X^u,\qquad G^a=X^v Q,\qquad
 G^D\equiv\begin{cases}
 X & c,d\text{ both even},\\
 1 & \text{otherwise}
 \end{cases}\pmod M.
$$
The first two equalities are exact. In particular $G$ is invertible modulo $M$, and the formulas recover both bases from $G$ and the local sign of $X$.

To see the choice of exponents, replace $(u,v)$ by $(u+b,v+a)$ if needed. Over $\mathbb F_2$, if $(c,d)$ is nonzero and equals $(a,b)$ then $cu+dv$ is already odd. If the two vectors are independent, the replacement changes its parity. Thus we can arrange odd parity unless both $c,d$ are even. The exact identities give
$$
 G^{ad}X^{uc}=G^{bc}X^{vd}Y.
$$
Reduce modulo $M$. The factor $X^{uc+vd+1}$ equals its inverse there, so either sign of $ad-bc$ gives the same formula.

**Square case.** If the other center is a square with both multiplicities even, every odd prime $r\mid X+1$ satisfies
$$
 r\equiv1\pmod{2^{1+\nu_2(D)}}.
$$
Indeed $G^D\equiv-1\bmod r$. If $r-1=2^j m$ with $m$ odd and $2^j\mid D$, Fermat gives $G^{Dm}\equiv1$, a contradiction. [matchSquareOrder102](Generator102.lean) derives this directly from a match with at most six primes and an even pair of exponents in the second center. The determinant is nonzero by Stage 98. For $4\mid D$ the condition already forces all such primes to be $1\bmod8$. This goes beyond the usual condition $1\bmod4$ for primes dividing a square plus one.


## 6. Reproduction

Use Lean 4.24.0 and Mathlib v4.24.0, with Python 3.10 or later. Set `LEAN_PATH` to the compiled Mathlib and package library paths. From the repository root run

```sh
python3 stage102/verify102.py
python3 stage102/smooth102.py
```

The first command reconstructs the imported project modules in a temporary directory, checks the stated signatures and audits the public Stage 102 theorems for unexpected axioms. The second uses the Python standard library and the included [divisors](smooth102.txt). The logs are [verification.log](verification.log) and [smooth102.log](smooth102.log).

**Remaining question.** Can the orders of this single parameter be compatible with the factorization of both neighbors when only four primes are available there? In particular, even determinants are still possible. The parity assumptions in the table do not follow from primitivity.
