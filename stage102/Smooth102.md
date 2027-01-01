# A two-term obstruction for a common support of 2 and 3

**Proposition.** Let $X<Y$ have exactly the prime divisors $2,3$ and suppose **either** $X\mid Y$ **or** $X<10^{26}$. For either choice of $\sigma\in\{-1,1\}$, the integers $X+\sigma,Y+\sigma$ cannot have the same set of exactly two prime divisors.

In particular, this rules out a row of this form in a match as soon as one adjacent row has exactly two primes. The proof uses a published logarithmic form bound and a finite integer computation. It is separate from the Lean proofs in this directory.

Write
$$
 X=2^a3^b,\qquad Y=2^c3^d,\qquad
 X+\sigma=p^e q^f,\qquad Y+\sigma=p^g q^h,
$$
where $5\le p<q$ are primes, all exponents are positive. When $X\mid Y$, we have $a\le c$ and $b\le d$. Put $\delta=|eh-fg|$.

## 1. The proportional case

Suppose $\delta=0$. Reducing the common exponent ratio gives $X+\sigma=z^i$, $Y+\sigma=z^j$ with $1\le i<j$ and $z$ odd with exactly two prime factors, those of $X+\sigma$.

If $\sigma=-1$, then $3\mid z^j+1$, so $z\equiv-1\bmod 3$ and $j$ is odd. Factoring the odd power and lifting at 3 give
$$
 \nu_2(Y)=\nu_2(z+1),\qquad \nu_3(Y)=\nu_3(z+1)+\nu_3(j).
$$
Since $Y$ has no other primes, $Y\le (z+1)j$, contradicting $z^j+1>(z+1)j$ for $z\ge5,\ j\ge3$ (by induction). For $\sigma=1$ and odd $j$, the same argument with $z-1$ gives $Y\le(z-1)j<z^j-1$.

For $\sigma=1$ and $j=2k$, $z^2\equiv1\bmod 24$. Lifting at 2 and 3 gives $Y\le(z^2-1)k$, so $k=1$ by the geometric sum. Thus $i=1$ and $Y=X(X+2)$. The number $X+2$ must be a power of 2 since $3\mid X$. If $4\mid X$ this is impossible modulo 4. Otherwise $X=2\cdot3^b$ and $3^b+1$ is a power of 2. Modulo 8 its valuation at 2 is 1 or 2, forcing $b=1$. Then $X+1=7$ has only one prime.

## 2. Two bounds for the determinant

We now have $\delta>0$. Suppose first that $X\mid Y$. By reducing both endpoint equations modulo $X$ and eliminating in turn the powers of $q$ and of $p$,
$$
 p^{2\delta}\equiv q^{2\delta}\equiv1\pmod X.
$$
Both squares are $1\bmod 24$. Lifting at 2 and 3 therefore gives
$$
 X\mid (p^2-1)\delta,\qquad X\mid(q^2-1)\delta. \tag{1}
$$
In particular $M=X/\gcd(X,\delta)$ divides both $p^2-1$ and $q^2-1$.

This implies $X<4\delta^3$. For $e+f\ge3$, $p^3\le X+1$ and $X\le\delta(p^2-1)<\delta(X+1)^{2/3}$, which suffices. For $e=f=1$ we have $q\equiv\sigma p\bmod M$. If $\sigma=-1$, $M\le q+p<2X/p$. If $\sigma=1$, $M\le q-p<X/p$. Thus $p<2\delta$ in either case. Now apply (1).

For both branches let $T=\log X$, $W=\log Y$ and $J=1+\log(2W)$ using natural logarithms. We use [Matveev's estimate in Ddamulira and Luca, Theorem 2, p. 162](https://pure.mpg.de/rest/items/item_3181483_1/component/file_3181485/content#page=7) for positive rational numbers. The expression is
$$
 \Lambda=2^{-c}3^{-d}p^g q^h-1=\sigma/Y.
$$
Take degree one, four terms, logarithmic height parameters $\log 2,\log 3,\log p,\log q$ and coefficient bound $2W$. Indeed each individual prime power on the right is at most $Y$, and $\log 2>1/2$. Since $\log 2<0.7$ and $\log 3<1.1$, we have $1.4\cdot 30^7\cdot 4^{4.5}\log 2\log 3<2\cdot10^{13}$. The resulting bound is
$$
 W < C J\log p\log q \le C J T^2,\qquad C=2\cdot10^{13}.
$$
Crucially the two logarithms of the unknown primes cancel in
$$
 \delta\le\max(eh,fg)\le\frac{TW}{\log p\log q}<C T J. \tag{2}
$$

Since $\log C<31$, $J<33+\log J+2\log T$, so $J<66+4\log T$ by $\log J\le J/2$. If $T\ge150$ then $J<T$ and $X>10^{26}$, so our assumptions imply $X\mid Y$. Thus $T<2+3(31+2\log T)<T$ by $X<4\delta^3$ and (2), a contradiction (check the last inequality at 150 and differentiate). With $T<150$, substituting $J<66+4\log150$ back into the first inequality gives $J<50$. Consequently
$$
 X<2^{220},\qquad \max(eh,fg)<10^{15}\operatorname{bitlength}(X)=:D.
$$
Here $\operatorname{bitlength}(X)$ is the number of digits in base two. The certificate below uses only these last two bounds and, when $X\ge10^{26}$, (1).

## 3. Covering the possible small centers

Run `python3 stage102/smooth102.py` from the repository root with Python 3.10 or later. This checks all $a,b\ge1$ with $X<2^{220}$ and both signs. The only data file is [smooth102.txt](smooth102.txt), a list of 458 proper divisor witnesses. They were found with SymPy and are verified during the run, which uses only the Python standard library. The assertions are required.

For each $n=X+\sigma$, first test primes below 5000. If $X\ge10^{26}$ and one divides $n$, use (1) to reject the case when $X/\gcd(X,p^2-1)>D$. Prime values and powers of a single small prime are excluded as well.

For $X\ge10^{26}$ the function `large_test` looks for a divisor of $n$ by enumerating the possible least prime in (1). Indeed $5\le p\le\sqrt n$. Write $\gcd(X,\delta)=2^i3^j\le D$. For each $0\le i\le a$ with $2^i\le D$, choose the largest $v\le b$ with $2^i3^v\le D$. Since $v\ge j$ we have
$$
 p^2\equiv1\pmod{2^{a-i}3^{b-v}}.
$$
Thus $p\equiv\pm1$ modulo $A=2^{\max(0,a-i-1)}$ and independently $p\equiv\pm1$ modulo $B=3^{b-v}$. This follows by factoring $p^2-1$ and using $\gcd(p-1,p+1)=2$. The four classes modulo $AB$ are $1,-1,1-2u,2u-1$ with $u=A(A^{-1}\bmod B)$. Duplicated classes are harmless, and if $B=1$ the inverse is represented by 0. If any divisor is found, the calculation below tests the entire input $n$, irrespective of which divisor was found first. If none exists, the necessary least prime cannot exist.

For smaller $X$ without a trial divisor, the text file either supplies a proper divisor or the program proves $n$ prime. To check primality when $\sigma=1$, find a unit of order $X=n-1$ modulo **each** prime $r\mid n$ simultaneously. This is done by verifying that the $X$-th power is 1 modulo $n$ and that each power with exponent $X/2$ and $X/3$ differs from 1 by an integer coprime to $n$. As 2 and 3 are the only primes of $X$, this forces $r\ge n$.

For $\sigma=-1$, perform the same order check with the element $z$ in the quadratic algebra defined by $z^2-tz+1=0$. Each of the two lower powers minus 1 has coefficients whose joint gcd with $n$ is 1. Check also $\gcd(t^2-4,n)=1$. Modulo each $r\mid n$ the algebra is a product of two copies of the prime field or the field of $r^2$ elements. In either case every unit has order at most $r^2-1$. The order of $z$ is $X=n+1$, impossible for a prime $r\le\sqrt n$. Thus $n$ is prime. These are witness checks. Failure to find a witness halts the run.

## 4. A lattice bound for the larger entry

For each remaining input let $P$ denote the divisor just obtained (called `h` in the script), and let $Q$ be the result of removing all whole powers of $P$ from $n$. Apart from the verified single-prime cases the script checks $P,Q>1$ and $\gcd(P,Q)=1$. Under our hypothesis they must be powers of the two different primes. Write $P=p^\alpha$, $Q=q^\beta$ after interchanging $p,q$ and their exponents if necessary. This argument uses no assumption that the supplied divisor is itself prime. We have
$$
 (Y+\sigma)^{\alpha\beta}=P^{\beta g}Q^{\alpha h},\qquad
 0<\beta g\le fg<D,\quad 0<\alpha h\le eh<D.
$$
Since $Y=2^c3^d$, the nonzero vector $(\beta g,\alpha h)$ must lie in both $L_2(c)$ and $L_3(d)$, where
$$
 L_r(k)=\{(i,j)\in\mathbb Z^2: P^{2i}Q^{2j}\equiv1\bmod r^k\}.
$$
The bases are prime to 6. These lattices are nested as $k$ increases, and the vector has squared Euclidean norm less than $2D^2$.

The function `limit` starts with the standard basis of $L_r(0)$. Given a basis $u,v$ at level $k-1$, compute the two images $s,t$ modulo $r^k$ under the displayed multiplicative map. Their subgroup has order at most $r$ because both reduce to 1 at the previous level. This also holds at $k=1$ since units prime to 6 have square 1 modulo 2 and 3. If both are 1 the basis is unchanged. Otherwise swap to ensure $s\ne1$, then $s$ has order $r$. Choose $j$ with $ts^j=1$. The vectors $ru,v+ju$ belong to the next lattice and have index $r$ in the old one, so they are a basis.

Integer row operations produce a basis $u,v$ with $\|u\|\le\|v\|$ and $2|\langle u,v\rangle|\le\|u\|^2$. The shorter vector is shortest because
$$
 \|mu+nv\|^2\ge(m^2-|mn|+n^2)\|u\|^2\ge\|u\|^2
$$
for nonzero integer pairs $(m,n)$. Once the squared length exceeds $2D^2$, the corresponding exponent of $Y$ must be strictly below that level. The program must reach this stopping test for both primes. Exhaustion of the loop bound is a failure, never an exclusion.

Finally enumerate $1\le c<k_2$, $1\le d<k_3$ up to these two stopping levels, even if a multiplicity decreases. For $Y>X$, a candidate must share primes with $P$ and $Q$, and repeatedly removing the gcd with $n$ from $Y+\sigma$ must leave 1. We also check the reverse inclusion by repeatedly removing the gcd with $Y+\sigma$ from $n$. This matters for $(X,Y,\sigma)=(384,4374,1)$, where $385=5\cdot7\cdot11$ and $4375=5^4\cdot7$. The prime 11 disappears. These checks use no prior factorization.

## 5. Result

The [run log](smooth102.log) accounts for all 30,178 signed cases.

| Outcome | Cases |
|---|---:|
| Prime or verified prime power | 381 |
| Rejected by (1) at a small prime | 21,020 |
| No eligible divisor in the large range | 4,576 |
| Tested by both lattices | 4,201 |
| Remaining | 0 |

Sixteen of the lattice cases used divisors found in the large range. The largest stopping levels were 203 at 2 and 126 at 3. This finishes the proposition. The proof leaves open the case of a decrease in a multiplicity of the $2,3$ row with $X\ge10^{26}$, and the case of an adjacent row with more than two primes.
