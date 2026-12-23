# Quadratic reciprocity and the gap in Erdős #850

Mateo Cebrián Fraile · 22 December 2026 · Partial results for review

Write $X_i=x+i$, $Y_i=y+i$ for positive integers $x<y$ and $0\le i\le2$. Assume that each $X_i$ has the same prime divisors as $Y_i$. Set $D=y-x$, write $v=v_2$, and let $o(n)=n/2^{v(n)}$. The following arguments have no search bound.

## 1. The gap cannot be 4 modulo 8

**Theorem.** Either $x\equiv y\pmod8$, or the two starts can be named $u,v'$ in some order with

$$
u\equiv0,\qquad v'\equiv6\pmod8,\qquad
o(u)\equiv3,\qquad o(v'+2)\equiv1\pmod4.
$$

Moreover, if $x$ is 2 or 4 modulo 8, then $x\equiv y\pmod{16}$. In particular $v(D)\ne2$. Since the same position is divisible by 3 in each triple, the gap is either a multiple of 24 or has valuation 1 at 2 in the exceptional case.

**Proof.** Parity matches. For odd starts [the crossed endpoint argument, section 1](ODD_ENDPOINTS.md) gives $x\equiv y\pmod8$ without using the middle. In brief, put $A(n)=(n-1)/2$ and $B(n)=(n^2-1)/8$ modulo 2 for odd $n$. Reciprocity for $x,y+2$ gives $B(x)+B(y)=A(x)(A(y)+1)$ since the two symbols reduce to those of $-2$ and $2$. Swapping $x,y$ forces both bits to agree.

For even starts put $W=(x+1)(y+1)$. Take any of the four endpoints $E=2^r H$, $H$ odd. Write $s=-1$ at the left endpoint and $s=1$ at the right. Every prime of $W$ divides both middles, so $E\equiv s$ at each such prime. Every prime of $H$ divides both corresponding endpoints, so both middles equal $-s$ there and $W\equiv1$. Thus by Jacobi reciprocity

$$
\left(\frac{2}{W}\right)^r (-1)^{A(H)A(W)}
=\left(\frac{s}{W}\right). \tag{1}
$$

These reductions use congruences at primes only, with multiplicities in the Jacobi products.

If $x\equiv y\pmod4$, then $W\equiv1\pmod4$. Taking an endpoint with $r=1$ forces $(2/W)=1$. Hence $W\equiv1\pmod8$ and the odd middles coincide modulo 8.

Otherwise write $u\equiv0$ and $v'\equiv2$ modulo 4. Now $W\equiv3\pmod4$. At $L=(u+2)/2$ and $R=v'/2$, (1) requires

$$
(2/W)=(-1/L)=-(-1/R).
$$

| $(u,v')$ modulo 8 | $(2/W)$ | $(-1/L)$ | $-(-1/R)$ |
|---|---:|---:|---:|
| $(0,2)$ | −1 | +1 | −1 |
| $(0,6)$ | +1 | +1 | +1 |
| $(4,2)$ | +1 | −1 | −1 |
| $(4,6)$ | −1 | −1 | +1 |

Only $(0,6)$ remains. At the two endpoints $u,v'+2$, (1) now gives the asserted signs of the odd parts.

Finally suppose both starts are 4 modulo 8. Fix $L=(x+2)/2\equiv3\pmod4$ and let $H$ be either $x/4$ or $y/4$. The support equalities give $(H/L)=(-2/L)$ and $(L/H)=1$. By reciprocity $(-1/H)=(-2/L)$ is fixed. For starts 2 modulo 8 take $L=x/2\equiv1\pmod4$ and $H=(x+2)/4$ or $(y+2)/4$. Here $(H/L)=(2/L)$ and $(L/H)=(-1/H)$, so again $H$ has a fixed residue modulo 4. This proves the refinement modulo 16.

[Finite controls](reciprocity.py) independently enumerate necessary crossed Jacobi signs. The [counts](reciprocity.log) describe sign-compatible pairs only. The proof does not depend on these counts.

## 2. Two divisible positions

**Corollary.** For any two distinct positions $i,j$ with $X_i\mid Y_i$ and $X_j\mid Y_j$,

$$
k=\frac{D}{\operatorname{lcm}(X_i,X_j)}\ne 2p^h
$$

for every odd prime $p$ and every $h\ge1$. This completes the exponent range left in [the previous two-prime note](EVEN_TWO_PRIME_MULTIPLIERS.md). We use the [known prime-power exclusion, section 1](SMALLER_START_BOUND.md), so each position contains at least two distinct primes. No numerical bound from that note is needed.

Suppose $k=2p^h$. For nonadjacent positions and odd starts we would have $v(D)=1$, impossible. For even starts, the odd middle $x+1$ is coprime to both endpoints and all its primes divide $D$. It would be a power of $p$. The same nonadjacent argument excludes $k=4p^h$ as well, using $v(D)\ne2$ for odd starts.

For adjacent positions put $z=X_\ell$ at the remaining position and choose $e=\pm1$ so the divisible pair is $z+e,z+2e$. Then

$$
Y_\ell=z+2p^h(z+e)(z+2e).
$$

All primes of $z$ divide the gap, so only 2 and $p$ are possible. Both must occur. Write $z=2^c p^d$. If $c\ge2$ then $v(z+2e)=1$ and $v(D)=2$, impossible. Thus $c=1$, $8\mid D$ and $Y_\ell=2p^f$ with $f>d$. Since $p$ divides neither other position, $d=v_p(D)=h$. With $K=p^h$ we obtain

$$
p^{f-d}=1+(2K+e)(2K+2e)=4K^2+6eK+3.
$$

Reduction modulo $p$ forces $p=3$. The right side exceeds 3 and equals 3 modulo 9, a contradiction.

## 3. Rational multipliers and a family with unbounded F

Reduce $D/(X_0X_1X_2)=a/b$ and put $F=b+2a$. Suppose 2 increases in exponent at an endpoint and $4\mid b$. Then

$$
8\mid b,\qquad a\equiv o(b)\pmod4. \tag{2}
$$

Indeed both starts are even. If the endpoint divisible by 4 stays on the same side, the other endpoint has valuation 1 throughout. Growth must be at the endpoint of initial valuation $r\ge2$, giving $v(D)=r$ and $v(b)=r+1-r=1$, impossible. Hence the exceptional pair in section 1 occurs. The initial endpoint divisible by 4 has valuation $r\ge3$, $v(D)=1$ and $v(b)=r$. For $x\equiv0\pmod8$ the three initial odd parts are $3,1,1$ modulo 4 and $D/2\equiv3$. For $x\equiv6\pmod8$ they are $3,3,1$ and $D/2\equiv1$. In both cases the product of the three odd parts equals $D/2$ modulo 4. Cancelling odd factors proves (2).

If $F=2q^j$ with $q$ an odd prime and $j\ge1$, the two endpoint growth supports are disjoint, nonempty and contained in $\{2,q\}$ by [the growth identity](RATIONAL_SLOPE.md). Thus 2 grows at one endpoint. Also $b$ is even, $a$ odd and $4\mid b$. Consequently (2) applies, equivalently $8\mid b$ and $q^j\equiv o(b)\pmod4$. This excludes, for example, **every** reduced slope $(q^j-2)/4$, and $(q^j-4)/8$ for $q^j>4$ congruent to 3 modulo 4. These exclusions extend beyond any fixed search height. They leave the general growth of $F$ open.

See also the [finite application through 3000](SLOPE_3000.md). Developed with OpenAI ChatGPT (GPT-6, Codex). Independent review and assessment of priority are pending.
