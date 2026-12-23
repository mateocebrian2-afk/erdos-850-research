# Two divisible positions and a multiplier supported on 2 and one odd prime

Mateo Cebrián Fraile · 22 December 2026 · Computer-assisted partial results for review

Suppose positive integers $x<y$ have matching prime supports at offsets $0,1,2$. Choose distinct positions $i,j$ with $x+i\mid y+i$ and $x+j\mid y+j$, and suppose

$$
k=\frac{y-x}{\operatorname{lcm}(x+i,x+j)}=2^s p^h,\qquad s,h\ge1,\quad p\text{ an odd prime}.
$$

Let $z$ be the remaining lower entry and $Y$ the corresponding upper entry.

**Reduction.** Necessarily $z=2^c p^d$ with $d\ge1$ and

| Divisible positions | Necessary $c$ | Additional conditions |
|---|---:|---|
| Adjacent | $s+1$ | $s\ge2$, $d\ne h$. If $d>h$, then $s$ is even and $z=x+2$. |
| Both endpoints | $s$ | $s\ge3$, $d\ne h$. |

In particular the remaining entry must gain a factor of 2 in its quotient, in the sense $v_2(Y)>v_2(z)$. This reduces each $s$ to a single possible initial valuation in each geometry. [The case of 4 times an odd prime power](CRITICAL_FOUR.md) gives further exclusions for $s=2$.

## 1. Valuations

We use the [known prime power exclusion, section 1](SMALLER_START_BOUND.md) and [reciprocity](RECIPROCITY.md). The latter excludes $s=1$ throughout and $s=2$ for the endpoint pair. For adjacent positions write $e=\pm1$ so the divisible entries are $z+e,z+2e$. Then
$Y=z+k(z+e)(z+2e)$. Every prime of $z$ divides the difference, hence divides $2k$. For the endpoint pair $z=x+1$ is coprime to both endpoints, so its primes divide $k$. Thus in either case $z=2^c p^d$ and $Y=2^b p^f$ with all four exponents positive. The endpoint pair consequently has odd starts and $Y=z+k(z^2-1)$.

Write $a=s+1$ for adjacent positions and $a=s$ for the endpoint pair. For $c\ne a$ we have $b=\min(c,a)$. Indeed $v_2(Y-z)=a$ except for adjacent positions with $c=1$, where it is larger than $a$. Hence $f>d$ since $Y>z$, and $d=v_p(Y-z)=h$.

## 2. Excluding unequal valuations

Assume $c\ne a$. Put $m=|c-a|$, $u=2^m$, $K=p^h$, $t=f-h$, so $z=2^c K$. For adjacent positions let $W=(z+e)(z/2+e)$. The exact equations are

| Positions | $c<a$ | $c>a$ |
|---|---|---|
| Adjacent | $p^t=1+uW$ | $p^t=u+W$ |
| Endpoint pair | $p^t=1+u(z^2-1)$ | $p^t=u+z^2-1$ |

In all four cells $p^t>K^2$ since $z\ge2K$, $K\ge3$ and $(2K-1)(K-1)>K^2$. Thus $t>2h$. For the endpoint pair $K^2\mid u-1$. In its right cell $u\ge4$, so $p^t\equiv-1\pmod4$ forces $t$ odd. Then $u\mid p^t+1$ implies $u\mid p+1$, contradicting $K^2\le u-1$. This removes that cell.

For either adjacent cell we have $K\mid u+1$. In fact $u+1$ must have a prime factor other than $p$. The odd integer $L=1+k(z+e)>1$ is the quotient at $z+2e$. Every prime $\ell$ of $L$ divides $z/2+e$, and $k\equiv e\pmod\ell$. Since one of $z/2,k$ is $u$ times the other, $\ell\mid u+1$. Also $\ell\ne p$.

### A lower and upper bound for t

In the three remaining cells $u\mid p^t-1$. Let $R$ be the larger 2-part of $p-1,p+1$. The odd-exponent factorization and, for even $t$, the identity $v_2(p^t-1)=v_2(p^2-1)+v_2(t)-1$ give $u\le Rt$.

For the endpoint pair $R\le p+1\le\sqrt{u-1}+1$. For adjacent positions set $w=(u+1)/p>1$. Then $R\le p+1\le u$, so $R\mid u$. From $p\equiv\pm1\pmod R$ and $pw=u+1$ we get $w\equiv\pm1\pmod R$ with the same sign. Hence $R\le\min(p+1,w+1)\le\sqrt{u+1}+1$. In both cases $R\le2\sqrt u$. Since $h\le m+1$ and the table gives $p^t<2^{2c+m+2}K^2$, we have

$$
2^{m/2}/2\le t < B=2c+3m+4. \tag{1}
$$

The leading term in the table is $2^N K^2$, where $N=2c-1+m,2c-1,2c+m$ for the adjacent left, adjacent right and endpoint left cells respectively. In all three

$$
0<|p^{t-2h}2^{-N}-1|<5/z.
$$

Indeed $W=z^2/2+3ez/2+1$ and in the adjacent right cell $u\le2^{c-1}\le z/6$. Nonvanishing follows from $t>2h$. Apply [Matveev's inequality as stated by Luca and Oyono, Theorem 2](https://math.colgate.edu/~integers/n33/n33.pdf) over the rationals with two bases $p,2$, heights $\log p,\log 2$ and exponent bound $B$. The constant $1.4\cdot30^5\cdot2^{4.5}$ is below $8\cdot10^8$. Comparing logarithms, using $\log p<m+1$, yields

$$
c<3+8\cdot10^8(m+1)(1+\log B). \tag{2}
$$

Here and below $\log$ is natural. If $m\ge100$, then $2^{m/2}/2>3(3m+4)$ by comparison at 100 and monotonicity of the ratio. Thus (1) gives $B<3c$ and $c>10^{14}$. If $c\ge10^{14}$, we always have $B<3c$ (also for $m<100$). Put $v=\log(c/10^{14})\ge0$. By (1), $m+1<1+2\log_2(6c)<101+3v$ and $1+\log B<35+v$. But
$3+8\cdot10^8(101+3v)(35+v)<10^{14}e^v$, e.g. by the first three Taylor terms. This contradicts (2). Therefore

$$
m<100,\qquad c<10^{14},\qquad 0<t<10^{15}.
$$

### Exact finite check

[dyadic_check.py](dyadic_check.py) verifies the supplied [integer certificates](dyadic_certificates.txt). Each P row proves primality of its first number $n$ by exhibiting an element of order $n-1$ modulo $n$, using the complete factorization of $n-1$ into already certified primes. Each F row factors $2^m\pm1$ exactly. No probabilistic primality test is needed.

For $1\le c<256$ substitute directly. For $c\ge256$ all remaining cells require
$p^t\equiv 1+\sigma u\pmod{2^{255}}$ with $\sigma=1$ for adjacent and $-1$ for the endpoint pair. The checker lifts the exponent classes from modulus 2. The order stays fixed or doubles on passing from $2^i$ to $2^{i+1}$, so keeping the old representative and its translate by the old order in the doubling case exhausts all lifts. Each final period exceeds $10^{15}$ and no representative is in the required range. The [run](dyadic_check.log) covers 417 parameter sets and 359,381 direct substitutions. This proves $c=a$.

## 3. What the equal valuations force

For adjacent positions put $T=2^s p^d=z/2$, $A=2^s p^h=k$, $M=2T+e$, $V=T+e$. Then $Y/2=T+AMV$. If $d=h$, every prime of $C=1+2AV>1$ must divide $M$ and $A+e$, which are coprime. For the endpoint pair $d=h$ would give $Y=z^3$. Every prime of $z^2+z+1$ would divide $z-1$, hence be 3, whereas this factor exceeds 3 and if divisible by 3 is exactly divisible by 3. Thus $d\ne h$ throughout.

The unequal $p$-valuations give $f=\min(d,h)$. In both geometries the equal initial 2-valuations imply $b>c$. Write $t=b-c>0$ (a new exponent) and $q=p^{|h-d|}$. We obtain

| Positions | $d<h$ | $d>h$ |
|---|---|---|
| Adjacent | $2^t=1+qMV$ | $2^t=q+MV$ |
| Endpoint pair | $2^t=1+q(z^2-1)$ | $2^t=q+z^2-1$ |

For adjacent positions $2^t>2^{s+1}$. Since $MV=2T^2+3eT+1\equiv1+2^s\pmod{2^{s+1}}$, either cell implies $q\equiv2^s-1\pmod{2^{s+1}}$. Hence $|h-d|$ is odd and $p\equiv2^s-1$ modulo $2^{s+1}$ (raising to an odd exponent is invertible on the group of odd residues and fixes this involution).

Suppose now that $d>h$ in the adjacent case. Then $q=T/A\le T/12$. The right side $2T^2+3eT+1+q$ lies strictly between $2T^2$ and $2(T+1)^2$ for $e=1$, and between $2(T-1)^2$ and $2T^2$ for $e=-1$. Thus $t$ is even. At any prime of $C$ we have $2T=-e$, $A=-e$ and $2^t=q=1/2$ in the residue field. So 2 has odd order. Writing $r=d-h$, the relation $p^r=1/2$ gives $2^{(s+1)r-d}=(-e)^r$. As $r$ is odd, this forces $e=-1$.

At any prime of $L=1+AM$ we have $T=-e$, $A=e$, $2^t=q=-1$. Thus the order of 2 is divisible by 4, since $t$ is even. Yet $2^{sr}=(-e)^r(-1)^d$ is a sign, forcing $sr$ even. Hence $s$ is even. This proves the reduction. In particular for odd $s$ and adjacent divisible positions, the remaining position must also divide its partner, since $d<h$ gives $f=d$ and $b>c$.

For the endpoint pair the equal-valuation equations still need to be treated for $s\ge3$. For adjacent pairs with $s=2$ see the [additional argument](CRITICAL_FOUR.md). This work does not cover triples without two divisible positions or other prime supports for $k$.

~~~bash
python3 dyadic_check.py | diff -u dyadic_check.log -
~~~

Developed with OpenAI ChatGPT (GPT-6, Codex). Independent mathematical review and priority assessment are pending.
