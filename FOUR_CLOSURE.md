# Excluding every multiplier 4 times an odd prime power

Mateo Cebrián Fraile · 22 December 2026 · Erdős #850 · Computer-assisted partial theorem for review

Let $1\le x<y$ and suppose that $x+i$ and $y+i$ have the same prime divisors for $i=0,1,2$. Choose any two different positions $i,j$ for which $x+i\mid y+i$ and $x+j\mid y+j$, and put

$$
k=\frac{y-x}{\operatorname{lcm}(x+i,x+j)}.
$$

**Theorem.** For every odd prime $p$ and every integer $h\ge1$, we have $k\ne4p^h$.

There is no height restriction. The conclusion depends on the two divisibilities. The proof uses [reciprocity](RECIPROCITY.md) for the nonadjacent pair, the [dyadic reduction](DYADIC_REDUCTION.md) for the adjacent pair, and [the reduced-difference sieve](CRITICAL_FOUR.md) for odd differences through 19. Below we explain why only finitely many exponent pairs need further testing, and how to exclude all primes simultaneously for each pair.

**Additional conclusions.** For any adjacent pair with $k=2^s p^h$, $s\ge2$, write the remaining lower entry as $z=2^{s+1}p^d$ as required by the dyadic reduction. Then $d<3000$ and $h\le5000$. Moreover if this entry fails to divide its partner, then $4\mid s$ and $d$ is even. These conclusions do not require the new residue calculation in sections 4–5.

## 1. Equations and notation

By reciprocity the nonadjacent case of the theorem is impossible. For adjacent positions retain general $s\ge2$ for now. Write $e=1$ if $z=x$ and $e=-1$ if $z=x+2$. Set

$$
T=2^s p^d,\quad A=2^s p^h,\quad M=2T+e,\quad V=T+e,\quad
b=|h-d|,\quad q=p^b.
$$

The entries $M,2V$ have respective integral quotients $C=1+2AV$, $L=1+AM$. Thus each prime of $C$ divides $M$, and each prime of the odd number $L$ divides $V$. By [sections 1–3 of the reduction](DYADIC_REDUCTION.md), $b$ is positive and odd, $p\equiv2^s-1\pmod{2^{s+1}}$, and the partner $Y$ of $z$ is $2^{s+1+t}p^{\min(d,h)}$ for an integer $t>0$. We have

$$
2^t=\begin{cases}
1+qMV & d<h,\\
q+MV & d>h.
\end{cases} \tag{1}
$$

The second case is precisely the failure of $z\mid Y$. There $t$ is even, $e=-1$ and $s$ is even by the same reduction. In the first case $t$ is also even. If $p\ne3$, then $T$ is nonzero modulo 3 and one of $M,V$ vanishes modulo 3. If $p=3$, then $3\mid q$. Either way $2^t\equiv1\pmod3$.

## 2. A factorization when d exceeds h

Suppose $d>h$. For each prime $\ell\mid L$ we have $T\equiv1$, $A\equiv-1$, $q=T/A\equiv-1$ and $2^t\equiv-1$ modulo $\ell$. Thus

$$
v_2(\operatorname{ord}_\ell 2)=1+v_2(t),\qquad 2^{sb}\equiv(-1)^d\pmod\ell.
$$

The second identity follows by raising $T\equiv1$ to the power $b$. If $d$ is even, then $v_2(s)\ge1+v_2(t)\ge2$, as claimed.

Suppose $d$ is odd. Then $h$ is even and $U=2^{(s+t)/2}p^{h/2}$ satisfies $Y/2=U^2$. The lower and upper entries at distance two give

$$
(U-1)(U+1)=LV,\qquad V=T-1.
$$

Both factors on the left exceed $V$. Indeed $2^t=2T^2-3T+1+q>T^2$ since $T\ge12$, hence $U>T$.

For every $\ell\mid L$, $U\equiv\pm1\pmod\ell$. Since $d$ is odd and $p^d\equiv2^{-s}\pmod\ell$,

$$
U\equiv U^d\equiv 2^{(td+sb)/2}\pmod\ell.
$$

The sign is the same at every such prime. In fact if $2^J$ is a sign and the order of 2 has 2-adic valuation $a$, the sign is positive for $v_2(J)\ge a$ and negative for $v_2(J)=a-1$. Here both $J=(td+sb)/2$ and $a=1+v_2(t)$ are independent of $\ell$. All primes of $L$ therefore occur on the same side of the factorization. The other factor is coprime to $L$, so divides $V$, a contradiction.

This proves the assertion for a nondividing position, and excludes **all** $d>h$ for $s=2$.

## 3. An absolute bound on the odd-prime exponents

When $d<h$ put $S=2^{t/2}$. From (1), $S^2\equiv1\pmod q$. Since $q$ is an odd prime power, $S=jq+\delta$ with $j\ge1$ and $\delta=\pm1$. Then

$$
j^2q+2\delta j=MV=2T^2+3eT+1,
\qquad 2\delta j\equiv1\pmod{p^{\min(b,d)}}.
$$

The integer $2\delta j-1$ is nonzero. Since $S<2T\sqrt q$ we have

$$
p^{\min(b,d)}\le2j+1 < 4\cdot2^s p^{d-b/2}+1+2/q.
$$

Here $1+2/q\le5/3$ and the left side is at least 3. Moving the additive term to the left gives $p^{\min(b,d)}<9\cdot2^s p^{d-b/2}\le12p^{1+d-b/2}$, since $2^s\le p+1$. As $3^{5/2}>12$ and $b$ is odd, this implies

$$
b\le5\quad(b\ge d),\qquad 3b\le2d+5\quad(b<d). \tag{2}
$$

For the logarithmic estimate take $n=2d+b$ when $d<h$ and $n=2d$ when $d>h$. Put $u=t-2s-1$. The leading term of (1) is $2^{2s+1}p^n$. The relative error is at most $(3T+1+1/q)/(2T^2)$ in the first case and $(3T+1+q)/(2T^2)$ in the second, where $q=T/A\le T/12$. Both are below $1.6/T\le0.4p^{-d}$. In particular $u>0$ and

$$
0<|\Lambda|=|u\log 2-n\log p|<p^{-d}. \tag{3}
$$

This follows from $|\log(1+v)|\le |v|/(1-|v|)$ and multiplicative independence. All logarithms are natural unless a base is shown.

Use [M. Laurent, *Linear forms in two logarithms and interpolation determinants II*, Acta Arith. 133 (2008), 325–348](https://doi.org/10.4064/aa133-4-3), Corollary 2 and Table 1 at $m=10$. The bases $2,p$ and their logarithms are positive, the field degree is 1, the coefficients $u,n$ are positive integers and we take $\log A_1=1$, $\log A_2=\log p$. With $B'=u/\log p+n$ the bound is

$$
\log|\Lambda|\ge -25.2\max\{\log B'+0.38,10\}^2\log p.
$$

If $d\ge3000$ then $n\le(8d+5)/3$ by (2) and $u<n\log_2 p+1$ by (3). Thus $B'<7d$ and (3) implies $d<25.2(\log(7d)+0.38)^2$. At 3000 the right side is below 2700, and its ratio to $d$ decreases thereafter. This proves $d<3000$. Equation (2) gives $b\le2001$ when $d<h$, hence $h\le5000$ in both cases.

## 4. A necessary divisor of the order multiplier

Return to $s=2$. Only $d<h$ is left. Write $g=\gcd(d,h)$, $D=d/g$, $r=b/g$, $w=p^g$. By [the previous sieve](CRITICAL_FOUR.md) we have $r\ge21$. Hence $b\ge21$ and (2) gives

$$
1\le D<3000,\quad r\ge21\text{ odd},\quad \gcd(D,r)=1,\quad 3r\le2D+5.
$$

First exclude $p\le10^6$. We have $2^t<64p^{2d+b}$ and $2d+b<8000$, so $t<160006$ in that range and $v_p(t)\le10$. By (1), $p^b\mid2^t-1$. Factoring $2^{(p-1)t}-1$ or applying odd-prime LTE gives
$b\le v_p(2^{p-1}-1)+v_p(t)$. This requires $2^{p-1}\equiv1\pmod{p^2}$. The [short check](four_small_primes.py) tries even the composite candidates in the required class $p\equiv3\pmod8$ through one million. There are [none](four_small_primes.log) satisfying this congruence.

Now $t<6+8000\log_2 p<p$, the second inequality holding at $10^6$ and increasing in margin. Put $m=\operatorname{ord}_p(2)$ and $k_0=t/m$. Since $p\equiv3\pmod8$, $(2/p)=-1$ and $v_2(m)=1$. Since $p\nmid k_0$, the valuation of $2^m-1$ equals that of $2^t-1$ at $p$. Also $2^{m/2}\equiv-1\pmod p$, so $p^b\mid2^{m/2}+1$. Therefore

$$
(p^b-1)^{k_0}\le2^{t/2}<8p^{d+b/2}.
$$

In particular $(b-1)k_0<d+b/2+1<4001$, hence $k_0\le200$. Bernoulli's inequality gives $(1-p^{-b})^{k_0}>1/2$. Consequently $p^{bk_0}<16p^{d+b/2}$, so

$$
2r k_0\le2D+r+2. \tag{4}
$$

For a known residue $t\bmod P$ with $P$ even and $t$ even, form a divisor of $k_0$ as follows.

* Start with $\gcd(t,2^{v_2(P)})/2$, using $v_2(m)=1$.
* For each $\ell=5,7,11,13$ for which $\ell(\ell-1)\mid P$, multiply by $\ell$ if $\ell\mid t$ and $2^t\not\equiv 1+(8+e)(4+e)\pmod\ell$.

Indeed if $\ell\mid t$ but $\ell\nmid k_0$, then $\ell\mid m\mid p-1$. Reducing (1) with $p\equiv1\pmod\ell$ gives precisely the rejected congruence. The factors added are pairwise coprime, so the resulting product divides $k_0$. Use it in place of $k_0$ in (4) as a necessary test.

## 5. Excluding the finite residue classes

For each odd test prime $\lambda<4500$ we have $p\ne\lambda$. Try every nonzero $w\bmod\lambda$, computing

$$
T=4w^D,\qquad q=w^r,\qquad A=Tq,\qquad M=2T+e,\qquad V=T+e.
$$

Require $2^t\equiv1+qMV\pmod\lambda$. Also require that if $1+2AV$ vanishes then $M$ vanishes, and if $1+AM$ vanishes then $V$ vanishes. These implications use exactly the two integral quotients. The allowed $t$ depend only on $t$ modulo $\operatorname{ord}_\lambda(2)$. Each prime may use a different $w$. Thus a genuine solution survives all these tests and the divisor test.

The [first implementation](four_closure.cpp) uses $P=5040$ and then $P=1441440=286\cdot5040$. At the first stage use all odd primes below 2600 whose orders divide 5040. At the second stage lift each surviving residue in all 286 ways and use further odd primes below 4500 whose orders divide the larger period, stopping when empty. To cache sets of residues the program multiplies $(D,r)$ by a common unit modulo $\lambda-1$, which permutes the possible bases. A unit $D+jr$ exists by coprimality and the Chinese remainder theorem. The normalization uses its inverse.

| First calculation | $e=-1$ | $e=1$ |
|---|---:|---:|
| Coprime exponent pairs | 1,193,459 | 1,193,459 |
| Triples $(D,r,t\bmod5040)$ after prime tests | 651,821 | 459,632 |
| After the divisor test | 18,384 | 8,865 |
| After lifting and applying the new divisor test | 3,163,336 | 1,569,038 |
| After the remaining prime tests | 0 | 0 |

The [second implementation](audit_four.cpp) instead lists successive powers of a primitive root in each field. It marks all equivalent pairs of exponents using unit multiples. It stores individual triples and lifts through ten intermediate periods, using primes below 4500 when their order first divides the current period. The order-2 prime is omitted. This gives two triples for $e=1$ and eight for $e=-1$ at period 110880, then zero for both at 1441440. Different schedules give different intermediate counts. Both calculations implement the same mathematical conditions.

This exhausts the remaining $d<h$ case and proves the theorem. The argument does not handle arbitrary multipliers or starts with fewer than two divisible positions.

## Reproduction

Use Python 3.10+ and a C++17 compiler with assertions enabled. Run from the repository root in Bash. See the [first log](four_closure.log) and [second log](audit_four.log). The linked earlier notes give the prerequisites and their checks.

~~~bash
set -eo pipefail
python3 four_small_primes.py | diff -u four_small_primes.log -
g++ -std=c++17 -O3 four_closure.cpp -o four_closure
./four_closure | diff -u four_closure.log -
g++ -std=c++17 -O3 audit_four.cpp -o audit_four
./audit_four | diff -u audit_four.log -
~~~

Developed with OpenAI ChatGPT (GPT-6, Codex). Independent mathematical review and assessment of priority are pending.
