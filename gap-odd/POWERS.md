# Common powers in the entry of valuation one

Under the [main hypotheses](README.md), put $x=\log M$, $g=\gcd(G,L)$ and suppose $g>1$. We prove the following for sufficiently large $M$.

1. $g$ is a prime $\ell\ge101$. It tends to infinity on any unbounded sequence with $g>1$.
2. Write $U=3^{G/\ell}Q^{L/\ell}$ and let $P$ denote the selected falling prime at $h$. Either
   * $k=1$, $U=2^s+1=3Q$ with $s$ prime, $G=L=\ell\equiv3\bmod4$, $v\equiv1\bmod4$ and $x<25\ell^2$, or
   * $W=m$ and $U-k=2^sP^a$ for $a\ge1$. If both retained rises at $h$ have even upper exponent, this requires $k=1$, $P=\ell\equiv7\bmod12$, $a$ even and $s$ odd.

Thus only the first alternative can occur when 2 rises at $k$. When 2 falls there, $k=1$ and three retained rises double exactly with one excess, the parity result forces the excess into the center. In that case the second alternative requires $P=\ell\equiv7\bmod12$. For $k=-1$ and $g>1$, the sole excess must instead be at $h$ and odd.

## 1. Proper divisors

For now set $U=3^{G/g} Q^{L/g}$. We have $W/2=U^g$, $g$ odd, $g=O(x)$ and $U\to\infty$ since $Q\to\infty$. Every prime factor of $g$ is at least 101 by [PR 123, PROOF §2](../gap-saturation/PROOF.md) applied at $t=2$ to $W/2$, which is either $n/2$ or $(H/2)^2/(n/2)$. In the latter expression one can add a multiple of the tested prime to the negative exponent.

For any proper divisor $j\mid g$ and odd prime $p\mid U^j-k$, lifting gives
$$
p^{\nu_p(W-2k)}\le (g/j)(U^j-k)\ll x(2M)^{1/101}<M^{.2}.
$$
No such $p$ is 3. If $W=n$, all three outside primes in this lower entry have powers exceeding $M^{.2}$. If $W=m$, the two retained rises have upper powers exceeding $M^{.4}$. Thus the only possible odd factor is $P$, and only for $W=m$. Also $\nu_2(U-k)=s$ since $g$ is odd.

Suppose $g$ composite. For each prime $l\mid g$, $\Phi_l(kU)$ is an odd factor of $U^l-k$, positive and greater than $l$ for large $U$, uniformly in $l$. It must be a power of $P$. If $P\mid U-k$, lifting forces $P=l$ with exponent one in this factor, impossible. Otherwise $kU$ has order $l$ modulo $P$. Thus all prime divisors of $g$ coincide and $g=l^b$ for some $b\ge2$. If $b\ge3$ then $\Phi_{l^2}(kU)>1$ is an odd factor of $U^{l^2}-k$ prime to $P$ by lifting, since $P\ne l$. This too is impossible. The only composite possibility is $g=l^2$ with $U-k=2^s$.

## 2. When $U-k$ is a power of two

Here $s\to\infty$. If $k=-1$, then $3\mid 2^s-1$ makes $s$ even. The two large coprime odd factors $2^{s/2}\pm1$ have only 3 and $Q$ available. One must be a power of 3, at most $3^{1+\nu_3(s)}\le3s$ by lifting, a contradiction.

Thus $k=1$ and $s$ is odd. We have $\nu_3(2^s+1)=1+\nu_3(s)$. For every proper divisor $b\mid s$, if $Q\mid 2^b+1$, then lifting gives $Q^{L/g}\le s(2^{s/3}+1)$. Multiplication by $3^{G/g}\le3s$ contradicts $U=2^s+1$ for large $s$. Hence $2^b+1$ is a power of 3 at most $3b$, forcing $b=1$ or 3. Since $s\to\infty$ this makes $s$ prime and $G/g=1$. By [PR 121, POWERS §1](../gap-doubling/POWERS.md) applied to the large power $2^s$ with $2^s+1=3Q^{L/g}$, we also have $L/g=1$.

It follows that $G=L=g$. The odd part at $h$ on this side is
$$
E=(U^g-1)/(U-1)\equiv g\bmod4.
$$
Since $E\equiv-1\bmod4$, $g$ cannot be a square. This finishes the composite exclusion in §1. We now have $g=\ell$ prime, $\ell\equiv3\bmod4$, and $v=\ell-2d\equiv1\bmod4$.

## 3. When $U-k=2^s P^a$ with $a\ge1$

Here $W=m$ and $g=\ell$ is already prime. Suppose both upper rise exponents at $h$ are even. By lifting, $P$ occurs in $\Phi_\ell(kU)$ with exponent $\mathbf 1_{P=\ell}$. All the other prime factors occur to even exponent. If $P=\ell$, then $\Phi_\ell(kU)=\ell z^2$, and reduction modulo 3 gives $\ell\equiv1\bmod3$.

If $P\ne\ell$ the cyclotomic factor is a square. Thus $U(U-k)$ and $U^\ell(U^\ell-k)$ have the same square class. Both are nonsquares by consecutiveness. The two totally positive norm-one units
$$
\theta(y)=2y-k+2\sqrt{y(y-k)},\qquad y=U,\ U^\ell
$$
belong to the same real quadratic field. They are algebraic integers by their traces and norms. The larger one is the unit of the actual upper pair at distance two. Its index exceeds one and must be a prime $r\ge101$ by [PR 119 §§6–7](../gap-indices/README.md). The smaller need not initially be fundamental. Write the two units as powers of the least totally positive unit, with exponents $b$ and $r$, $1\le b<r$.

In particular $\theta(U)^r=\theta(U^\ell)^b$. To compare their traces, set $V_0=2$, $V_1(T)=T$, $V_{j+1}=T V_j-V_{j-1}$. These satisfy $V_j(2)=2$, $V_j'(2)=j^2$ by induction. Put
$$
T(y)=-k\,\mathrm{Tr}(\theta(y))=2-4ky.
$$
Since $r$ is odd, $V_r(T(U))=(-k)^{r-b}V_b(T(U^\ell))$. Both sides before the sign factor are $2\bmod3$, forcing that factor to be $+1$. But
$$
\nu_3(V_r(T(U))-2)=\nu_3(U),\qquad
\nu_3(V_b(T(U^\ell))-2)\ge\ell\nu_3(U).
$$
The first equality uses $3\nmid r$, and the second only integrality. This contradiction proves the assertion without assuming $b\mid r$.

### Excluding the remaining even pair for $k=-1$

Suppose still that both upper rises at $h$ are even. We have just shown that $P=\ell\equiv1\bmod3$. By [PR 121 §5](../gap-doubling/README.md), the upper column at $h$ is nonzero modulo 2 after deleting 2 and 3. Therefore $a+1$, the upper exponent of $P$ by lifting, is odd. This makes $a$ even. Reduction of $U-k=2^s P^a$ modulo 3 gives $(-1)^s\equiv-k\bmod3$.

If $k=-1$, then $s$ is even. Put $B=2^{s/2}P^{a/2}$. The factorization
$$
U=B^2-1=(B-1)(B+1)=3^{G/\ell}Q^{L/\ell}
$$
has two large coprime odd factors since $B$ is even and $U\ge Q\to\infty$. One factor must equal $3^{G/\ell}$. This is too small, uniformly even for growing $\ell$, since
$$
\frac{\log 3^{G/\ell}}{\log U}
=\frac{G\log 3}{\log(W/2)}
\le\frac{.005x}{\log((M+k)/2)}<.01.
$$
Here $W=m$ and $3^G\le\sqrt Z$. Hence $k=1$ and $s$ is odd. Now $E=P^{a+1}z^2\equiv-1\bmod4$ forces $P\equiv3\bmod4$, giving $P=\ell\equiv7\bmod12$.

In fact the same factorization excludes **any** even $a$ for $k=-1$ in this second alternative. Even $a$ alone gives $P^a\equiv1\bmod3$, hence even $s$.

## 4. A quantitative restriction in the power-of-two case

Assume the alternative of §2 and suppose $x\ge25\ell^2$. We have $W=2U^\ell$, $U=2^s+1$, $R=2\cdot4^A3^{\ell-v} U^v$. Write $D=\gcd(X_h,Y_h)/2$, odd by the switch. By [PR 119, INPUTS §1](../gap-indices/INPUTS.md), $D\ge\sqrt{(M-1)/Z}/2$, so $\log D>.49x$. As $D$ divides both entries divided by two and $U-1$ is a power of two,
$$
D\mid\Phi_\ell(U),\qquad 4^A3^{\ell-v}U^v\equiv1\bmod D .
$$
Also $.97x/\ell<s\log2<x/\ell$ since $W\ge M/(4Z)$ and $U/2<2^s<U$. We have $.96x<2A\log2<x$ by the large change and the size of $R$.

Among $0,2A,4A,6A$ modulo $s$, two are within circular distance $s/4$. Thus $1\le j\le3$ and an integer $0<b\le3.1\ell$ satisfy $|\delta|=|bs-2Aj|\le s/4$, using $3/.97+1/(4\cdot101)<3.1$. With $\delta_\pm=\max(\pm\delta,0)$ put
$$
F(T)=2^{\delta_-}3^{(\ell-v)j}(T-1)^b T^{vj}-2^{\delta_+}.
$$
Then $F(U)\equiv0\bmod D$. The integer resultant with $\Phi_\ell$ is divisible by $D$ by the polynomial Bézout identity. It is nonzero, since equality at a primitive root of unity would equate an algebraic integer divisible by 3 to a power of two. Bounding the product over the roots gives
$$
\begin{aligned}
\log D&\le(\ell-1)(\log2+|\delta|\log2+3.1\ell\log2+3\ell\log3)\\
&<x/4+5.5\ell^2\le .47x ,
\end{aligned}
$$
a contradiction. This is a relative bound in the regime of the note. The preceding reductions still have ineffective thresholds.

## 5. Excluding a fixed $\ell$ when $L\ge2\ell$

Suppose $g=\ell$ stays fixed on a sequence with $M\to\infty$. Section 4 excludes the first alternative, so $W=m$ and $U-k=2^sP^a$. Pass to subsequences throughout to fix the roles and obtain all indicated limits. For a prime at position $h$ with exponents $r_i,w_i$ write
$$
x_i=\lim r_i\log q_i/x,\qquad y_i=\lim w_i\log q_i/x.
$$
We have $x_P\ge.46$. When $L\ge2\ell$, [PR 121 §4, (5)](../gap-doubling/README.md) gives
$$
s\log2\le\log Q+o(x)\le x/(2\ell)+o(x).
$$
Here the upper valuation at $h$ is $s+1$. As $\log U/x\to1/\ell$, we have $y_P\ge\lim a\log P/x\ge1/(2\ell)$.

We detail the change needed in [PR 123, PROOF §§2–6](../gap-saturation/PROOF.md). Use $f=h$, $e=0$, $t=2$, and the root
$$
L_0=(n/2)U,\qquad L_0^\ell=(n/2)^{\ell-1}(H/2)^2.
$$
The exponents in this equation are fixed and nonzero modulo $\ell$, so the formal degree and the monomial count of that proof apply. The branch at the **fall** $P$ has $L_0\equiv k^2=1\bmod P$, because $P\mid U-k$ and $P\mid n-2k$. Its derivative in the root variable is a unit for large $M$, since $P\to\infty$. Therefore at this label one imposes each Taylor coefficient over the rationals, using $\alpha_P=1/\ell$. At every other label keep the $\ell$ powers of the root separate, with $\alpha_i=1$. The argument in §4 there uses only positivity of $x_i,y_i$ at an included label. In particular it uses the minimum of $j r_i+j'w_i$ over retained Taylor degrees and does not require $r_i<w_i$.

With this choice equations (3) and (4) there require
$$
4(\ell-1)x_P y_P\le .01+19/120000.
$$
The left side is at least $.92(1-1/\ell)$, a contradiction.

## 6. Excluding a fixed $\ell$ when $L=\ell$

Now $v$ is odd and can be fixed. The previous lower bound on $y_P$ may fail. We change variables to exploit the two fixed primes. Put
$$
T=U-k=2^sP^a,\qquad I=2^A 3^{(G/\ell)(\ell-v)/2}.
$$
Then $m=2U^\ell$, $n=2I^2U^v$. Use limits
$$
\beta=\lim\ell a\log P/x\in[0,1],\qquad
\lambda=\lim\log I/x\in[.48,.5].
$$
We have $y_P\ge\beta/\ell$ and $\log T/x\to1/\ell$. We will show
$$
\boxed{\sum_i(\ell/d_i)x_i y_i\le\lambda\beta} \tag{1}
$$
where the two retained rises at $h$ have costs $d_i=\ell$, and if $\beta>0$ the fall $P$ is included with cost $d_P=1$. This is impossible since the left side is at least $.16+.46\beta$ and the right side is at most $.5\beta$.

### Local conditions

For positive integers $J,B$ use the $JB$ monomials
$$
I^i T^j,\qquad 0\le i<J,\quad 0\le j<B.
$$
They are formally independent in the indeterminates $I,T$. The substitution giving $n,m$ is a dominant generically finite map: first take an $\ell$-th root and then a square root. Thus a nonzero polynomial in $I,T$ has nonzero norm over $\mathbb Q(n,m)$.

At the position $h$ use local coordinates
$$
\xi=X_h/2=I^2 U^v-k,\qquad \zeta=Y_h/2=U^\ell-k .
$$
Above the origin the possible branches are
$$
U=\rho,\quad \rho^\ell=k,\qquad I=\pm\rho^{(\ell-v)/2}.
$$
The exponent is integral and the displayed values solve both equations. At each of the two rises the branch constants lie in a field of degree at most $\ell$. At $P$ we have $\rho=k$ and the branch is rational. The Jacobian determinant in $I,U$ is $2\ell I U^{v+\ell-1}$, a unit at every included prime for large $M$. As in PR 123 §4, lift the actual residue branch, fixing the irreducible factors and signs on a subsequence. The power series are integral in the corresponding completion and converge to the actual arguments by the unit derivatives. Conditions in a fixed number field are imposed using a rational basis.

For each included label choose $u_i>0$. Require vanishing of coefficients of $\xi^j\zeta^{j'}$ with $j x_i+j'y_i<u_i B$. The codimension $K$ is at most
$$
\sum_i d_i\left(\frac{u_i^2 B^2}{2x_i y_i}+O(B+1)\right).
$$
Take an integral basis over $\mathbb Q$ of the resulting space of dimension $D=JB-K$. Divide the vector of its evaluations by
$$
\prod_i q_i^{m_i},\qquad
m_i=\min\{j r_i+j'w_i\mid j,j'\ge0\text{ integral},\ j x_i+j'y_i\ge u_i B\}.
$$
This leaves an integral vector. At fixed dimensions the logarithm of the divisor is at least $(1-o(1))Bx\sum_i u_i$, by comparison with the positive limiting weights.

### Product estimate

At each of $\infty,2,3$ order the monomials by decreasing local magnitude and row-reduce the basis in those columns. For fixed dimensions this gives invertible rational changes from a finite list. Each new coordinate before common division is bounded locally by a constant times its pivot monomial. Over the three places the log product of **all** the monomials divided by $JBx$ is
$$
(B-1)\beta/(2\ell)+o(1),
$$
since $I$ is supported on 2 and 3, and the factor of $T$ away from those primes is $P^a$. Dropping columns at infinity cannot increase the product. At 2 and 3 there are $K$ omitted columns each, possibly different. Bounding the valuations at each place by those of $I^{J-1}T^{B-1}$ gives total loss at most
$$
Kx(J\lambda+B/\ell+o(1)).
$$
The common division saves at least $(1-o(1))DBx\sum_i u_i$, since the divisor is prime to 6.

A strictly negative upper bound for the resulting log product on scale $x$ at any fixed dimensions with $D\ge2$ contradicts the [Subspace Theorem, Evertse, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1). Indeed the integer vector has norm $\le\exp(O_{J,B,\ell}(x))$. Passing to a primitive vector does not increase the product or the norm. Any fixed proper rational subspace, or a zero vector infinitely often, would give a nonzero polynomial in $I,T$ vanishing on an unbounded subsequence. Taking the norm and clearing denominators yields a fixed nonzero polynomial relation in $n,m$, excluded by [PR 120 §3](../gap-classes/README.md). Equivalently one can multiply over the finitely many root choices, whose denominators here involve only constants and powers of $m$.

Take the height limit first with fixed dimensions, then $J=B^2$ and $B\to\infty$. We have $D/(JB)\to1$. Dividing the preceding bound by $JB^2x$ gives
$$
0\le \frac{\beta}{2\ell}+
\frac{\lambda}{2}\sum_i\frac{d_i u_i^2}{x_i y_i}-\sum_i u_i .
$$
Taking $u_i=x_i y_i/(\lambda d_i)$ proves (1), including $\beta=0$ when only the rises are used. This finishes the exclusion of every fixed $\ell$. No uniform use of the Subspace Theorem with a growing root degree is made.
