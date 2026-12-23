# Adjacent multipliers through 32 and a bound at the center

Mateo Cebrián Fraile · Erdős #850 · Computer-assisted partial results for review

Let $1\le x<y$ have matching prime supports at offsets $0,1,2$. Choose two distinct offsets $i,j$ with $x+i\mid y+i$ and $x+j\mid y+j$. Suppose

$$
A=k=\frac{y-x}{\operatorname{lcm}(x+i,x+j)}=2^s p^h
$$

for an odd prime $p$ and positive integers $s,h$. Let $z,Y$ be the lower and upper entries at the remaining offset.

* **Adjacent offsets require $s\ge6$.** In addition to [the previous exclusions](FOUR_CLOSURE.md), we rule out $8p^h,16p^h,32p^h$ for adjacent offsets with no height restriction.
* **If the two offsets are the endpoints, then $z\mid Y$.** In fact $z=2^s p^d$, $1\le d\le1259$, $d<h\le2098$, $h-d$ is odd, $3(h-d)\le2d+1$, and $v_2(p-1)=2s$. These bounds are analytic. For $s=3$ we also obtain a computational restriction in section 3.

We use the [dyadic reduction](DYADIC_REDUCTION.md), which gives $d\ge1$, $d\ne h$ and $Y=2^t z p^{\min(d,h)-d}$ with $t>0$. Put $b=|h-d|$, $q=p^b$, $g=\gcd(d,h)$, $D=d/g$, $r=b/g$, $w=p^g$.

## 1. The center cannot lose factors of p

For the endpoint pair $s\ge3$, $z=2^s p^d$. At $z-\epsilon$ for $\epsilon=\pm1$ the integral quotient is

$$
U_\epsilon=1+A(z+\epsilon)>1.
$$

Every prime $\ell$ of this odd quotient divides $z-\epsilon$. Thus $z=\epsilon$ and $A=-\epsilon/2$ modulo $\ell$.

Suppose $d>h$. Then $2^t=z^2+q-1$ lies strictly between $z^2$ and $(z+1)^2$ since $q=z/A$. Hence $t$ is odd and $t>1$. At every such $\ell$ we have

$$
q=z/A=-2,\qquad 2^{t-1}=-1,\qquad 2^{sb+d}=\epsilon^b(-1)^d\pmod\ell.
$$

The last equality follows from $z^b=2^{sb}q^d$. The order of 2 at every one of these primes has 2-adic valuation $1+v_2(t-1)$. When $2^N$ is a sign, it is positive if the order divides $N$ and negative if the order divides $2N$ but not $N$. Its sign is therefore determined by $v_2(N)$ and the 2-adic valuation of the order. The sign for $N=sb+d$ must be the same on both sides. Since both quotients have a prime divisor, $b$ is even.

If $p\ne3$, reducing $2^t=z^2+q-1$ modulo 3 gives $2^t=1$, impossible. If $p=3$, then $t>2s$ gives $v_2(3^b-1)=2s$. By lifting the exponent this equals $2+v_2(b)$, so $4\mid b$. Now $2^t=z^2\bmod5$, also impossible for odd $t$ since $5\nmid z$. This settles the case $d>h$.

## 2. Absolute bounds at the center

For $d<h$ we have
$$
2^t=1+q(z^2-1),\qquad A=zq,\qquad Y=2^t z.
$$
Modulo 3 either $3\mid q$ or $z^2=1$, so $t$ is even. Set $S=2^{t/2}$. Since $S^2=1\bmod q$ and $q$ is an odd prime power, $S=jq+\delta$ with $j\ge1$, $\delta=\pm1$.

If $b$ is even, then $W=z\sqrt q$ is an integer and $S^2=W^2-q+1$. Thus $q-1\ge2W-1$ and $q\ge2W$, contradicting $S\ge q-1>W$. So $b$ is odd. Since $t>2s$, the equation gives $v_2(p-1)=v_2(q-1)=2s$, in particular $2^s<\sqrt p$ and $p\ge65$.

We have $j^2q+2\delta j=z^2-1$ and $2\delta j+1\ne0$. Therefore
$$
p^{\min(b,2d)}\le2j+1<2\cdot2^s p^{d-b/2}+1+2/q .
$$
For $b\ge2d$ this would give $p^{2d}<2\sqrt p+2$. Otherwise $p^{3b/2-d}<3\sqrt p$. Since $b$ is odd and $p>3$, we get $3b\le2d+1$.

Put $n=2d+b$, $u=t-2s$. Then $2^u/p^n=1-(1-1/q)/z^2$, so
$$
0<|u\log 2-n\log p|<p^{-2d}.
$$
Indeed $-\log(1-v)\le v/(1-v)$ for $0<v<1$. Apply [Laurent, Corollary 2, Table 1](https://doi.org/10.4064/aa133-4-3) with the parameters of [section 3 of the previous note](FOUR_CLOSURE.md), degree 1, $\log A_1=1$, $\log A_2=\log p$ and $m=10$. For $d\ge1260$ we have $B'=n+u/\log p<(1+1/\log 2)(8d+1)/3<7d$. Hence
$$
2d<25.2\max\{\log(7d)+0.38,10\}^2.
$$
The right side equals 2520 at 1260 and its ratio to $d$ decreases thereafter. Consequently $d\le1259$, $b\le839$, $h\le2098$.

## 3. A common divisor for the endpoint quotients

At $\ell\mid U_\epsilon$ we now have $q=A/z=-1/2$ and $2^t=1$. Raising $z$ to power $r$ gives
$$
2^E=\epsilon(-1)^D\pmod\ell,\qquad E=sr-D,
$$
since $w^r=q$ and $r$ is odd. Negative exponents denote inverses. Both signs occur, so $E\ne0$. From the negative sign $v_2(t)>v_2(E)$. With $J=\gcd(|E|,t)$ we have $2J\mid t$ and $E/J$ odd. By the order of 2, the positive-sign quotient is supported on $2^J-1$, the negative-sign quotient on $2^J+1$. Indeed the orders divide $\gcd(2|E|,t)=2J$ and $2^E$ has the same sign as $2^J$.

**When $s=3$, $J\ge18$ and $4\nmid J$.** If $4\mid J$, each negative-sign prime has order divisible by 8 and hence is 1 modulo 8. Then 2 is a quadratic residue there, so the prime is 1 modulo 16. This contradicts $U_\epsilon\equiv9\pmod{16}$.

For $1\le J<18$ with $4\nmid J$, the [short check](dyadic_endpoints.py) factors $2^J\pm1$ by trial division. Neither quotient is square because $Y/z$ is already square, by [the two-square obstruction from Størmer's theorem](RATIONAL_SLOPE.md#2-conditions-on-exponent-parities). Each squarefree part is 1 modulo 8. At any prime of either squarefree part the opposite quotient is 1, so its squarefree part must be a quadratic residue there. Enumerating all nonempty subsets leaves just one pair of squarefree parts for each of $J=9,14,15$ and none elsewhere.

The remaining pairs fail modulo 37, 7 and 19 respectively. Each test prime avoids both supports and is below $p$. Allow either quotient to be its squarefree part times any square generated by its full prime pool. Try all nonzero $z,q$ modulo the test prime, requiring $1+zq(z+1)$ and $1+zq(z-1)$ to lie in the two allowed sets, and $1+q(z^2-1)$ to be a power of $2^{2J}$. Negating $z$ swaps the quotients, so one ordering suffices. See the [complete log](dyadic_endpoints.log). This leaves larger $J$ open.

## 4. Adjacent positions and the loss case for s = 4

For adjacent offsets take $s=3,4,5$. Recall [the previous argument](FOUR_CLOSURE.md). Here $z=2T$, $T=2^s p^d$, $M=2T+e$, $V=T+e$, with $e=1$ for $z=x$ and $e=-1$ for $z=x+2$. The quotients $C=1+2AV$, $L=1+AM$ are supported on $M,V$ respectively. We have $p\equiv2^s-1\pmod{2^{s+1}}$, $b$ odd, $t$ even, $d\le2999$ and
$$
2^t=\begin{cases}
1+qMV & d<h,\\
q+MV & d>h.
\end{cases}
$$
In the first case $b\le5$ or $3b\le2d+5$. In the second case the previous proof forces $4\mid s$, $e=-1$, $2\mid d$, leaving only $s=4$ here.

Suppose $d>h$. At each prime of $L$, $2^t=-1$ and $2^{4b}=1$ by section 2 of that proof. Thus $v_2(t)=1$. Set $U=4p^{d/2}$ so $T=U^2$. At each prime of $U+1$ we have $V=0$, $q=2^t$, and
$$
-1=U^b=2^{2b+td/2}.
$$
The exponent is even, so all these primes are 1 modulo 4. As $U+1\equiv5\pmod8$, one prime is 5 modulo 8, where the order of 2 has 2-adic valuation exactly 2. Hence $v_2(2b+td/2)=1$. Since $b$ is odd, $4\mid d$.

Now $p\equiv7\pmod8$ gives odd order of 2 modulo $p$ and also modulo $q$ by lifting. Since $S=2^{t/2}$ satisfies $S^2=1\bmod q$, write $S=jq+1$. With $T=Aq$ this gives
$$
(j^2-2A^2)q=-3A+1-2j.
$$
Here $j<\sqrt2 A$ since $S^2=2T^2-3T+1+q<2T^2$. Thus $q<6A=96p^h$. Since $p\equiv15\pmod{32}$ gives $p\ge47$, we have $b\le h+1$, hence $2b\le d+1$ and $2r\le D+1$. The code allows $2r\le D+2$.

## 5. The small-prime calculation

For $p\le10^6$ the [integer checker](dyadic_small.py) enumerates all primes in the required classes. For $1\le d\le15$ it tests the displayed right sides directly for powers of two, including all permitted $b$. For $d\ge16$ the relative error estimate in [section 3 of the previous note](FOUR_CLOSURE.md) requires $p^n$ to be within relative error $0.4p^{-d}<2^{-40}$ of a power of 2, where $n=2d+b$ or $2d$ respectively, $n<8000$.

For each prime the checker tests **all** $1\le n<8000$. Starting at 1, each multiplication by $p$ rounds down to 65 significant binary digits. The accumulated relative loss is at most $1-(1-2^{-64})^{7999}<2^{-51}$. If the mantissa in $[2^{64},2^{65})$ differs from both boundaries by more than $2^{27}$, the rounded value has relative distance greater than $2^{-38}$ from either power of two. This leaves ample margin after rounding. Otherwise the program checks the exact integer. The [log](dyadic_small.log) gives the counts.

## 6. A sieve for all larger primes

Take $p>10^6$. In both cases $q\mid 2^t-1$ and
$$
t<2s+2+n\log_2 p\le12+8000\log_2 p<p.
$$
The last inequality holds at one million and the margin increases. Write $m=\operatorname{ord}_p(2)$, $K=t/m$. As $p\nmid K$, lifting gives $p^b\mid2^m-1$. Thus $p^{bK}<2^t<2^{2s+2}p^n$. We use the weaker tests
$$
rK\le2D+r+2\quad(d<h),\qquad rK\le2D+2\quad(d>h).
$$

For a residue of $t$ modulo an even period $P$, form a divisor of $K$. Start with $\gcd(t,2^{v_2(P)})$ since $m$ is odd. For each $\ell=3,5,7,11,13,17,19$ with $\ell(\ell-1)\mid P$ and $\ell\mid t$, multiply by $\ell$ if
$$
2^t\not\equiv1+(2^{s+1}+e)(2^s+e)\pmod\ell .
$$
Otherwise stated, failure of this congruence prevents $\ell\mid m$, since that would imply $p\equiv1\bmod\ell$ and force the congruence in both equations. The factors are coprime. Substitute the resulting divisor for $K$ in the tests.

The [C++ program](dyadic_extension.cpp) starts with even $t$, coprime $1\le D\le2999$, odd $1\le r\le2001$, and the necessary bounds above. For $d>h$ it uses $4\mid D$ since $g$ is odd. It lifts each residue to all extensions at each successive period in the [log](dyadic_extension.log). For odd primes $\lambda<4500$ whose order of 2 first divides the current period after the initial period 2, it tries all nonzero $w\bmod\lambda$, computing $T=2^s w^D$, $q=w^r$ and $A=Tq$ or $T/q$ respectively. Require the appropriate equation for $2^t$ and both implications
$$
C=0\implies M=0,\qquad L=0\implies V=0\pmod\lambda.
$$
Multiplying both quotients by $q$ in the loss case preserves their zeros. Common unit multiples of $(D,r)$ modulo $\lambda-1$ permute the bases, justifying the cache. Bases may vary between primes.

| Case | Initial pairs per sign | Left at period 1,396,755,360 for $e=-1$ | Left for $e=1$ |
|---|---:|---:|---:|
| $s=3$, $d<h$ | 1,218,094 | 0 | 0 |
| $s=4$, $d<h$ | 1,218,094 | 1 | 2 |
| $s=4$, $d>h$ | 228,442 | 5 | excluded analytically |
| $s=5$, $d<h$ | 1,218,094 | 1 | 4 |

For the five loss residues the same field test at 4561, 4993 or 7393 eliminates each one. The program checks primality and period divisibility. For $d<h$ every residual has $r=1$.

* If $D=1$, then $d=b$. The bound in [section 3 of the previous note](FOUR_CLOSURE.md) gives $p^b<4\cdot2^s p^{b/2}+1+2/q$, impossible since $p^{b/2}>1000$.
* Otherwise $e=1$. At every prime of $L$ we have $T=-1$, $A=1$, $w=q=-1$ and $2^t=1$. Thus $2^s=(-1)^{D+1}$. For $s=4$ the sole remaining row has $D=6$, forcing support on 17 and $8\mid t$, contrary to the recorded residue $-4$ modulo the final period.
* For $s=5$ all four remaining rows have odd $D$. Hence $L$ is a power of 31. As $L\equiv1\bmod32$ the exponent is even, giving $L\equiv1\bmod64$. But $L=1+32p^h M\equiv33\bmod64$.

This exhausts the adjacent cases claimed here. The argument does not bound $s$ from above or settle arbitrary supports.

## Reproduction

Run in Bash with Python 3.10+ and a C++17 compiler, assertions enabled. Earlier notes include the prerequisites.

~~~bash
set -eo pipefail
python3 dyadic_endpoints.py | diff -u dyadic_endpoints.log -
python3 dyadic_small.py | diff -u dyadic_small.log -
g++ -std=c++17 -O3 dyadic_extension.cpp -o dyadic_extension
./dyadic_extension | diff -u dyadic_extension.log -
~~~

Developed with OpenAI ChatGPT (GPT-6, Codex). The C++ run was repeated with undefined-behavior checks. This is the same implementation. Independent human review and assessment of priority are pending.
