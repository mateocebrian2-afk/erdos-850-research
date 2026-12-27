# A rise beyond ten thirds at an endpoint

26 December 2026 · Erdős #850 · Proposed partial result for review

Let $M>N\ge3$ be integers with $\operatorname{rad}(N+i)=\operatorname{rad}(M+i)$ for $i=-1,0,1$. Put $X_i=N+i$, $Y_i=M+i$. Write $r=\nu_p(X_i)$, $s=\nu_p(Y_i)$ at each occurrence of a prime. Assume throughout that $2r\le5s$ at every position, equivalently $X_i^2\mid Y_i^5$.

**Claim.** At one or both endpoints some prime satisfies $3s>10r$. Equivalently, $Y_i^3\nmid X_i^{10}$ for at least one $i\in\{-1,1\}$. In addition, for $N\ge32$,
$$
\boxed{\displaystyle
 E_3=\prod_{i=\pm1}\frac{Y_i}{\gcd(Y_i,X_i^3)}>N^{4/13}.}
$$

The proof of the first claim is elementary for $N\ge2^{18}$. Two finite checks cover the remaining range. The second inequality requires no computation. Neither proof depends on the earlier polynomial certificates or the earlier exclusion through 140 million. Combined with [the proposed three-position result](THREE_RISES.md), at $N-1\ge2^{27}$ this requires a rise beyond three at the center, one beyond $10/3$ at an endpoint and one beyond $11/4$ at the other endpoint. The stronger endpoint is not specified in advance.

## 1. Keeping another layer of prime powers

Use the notation of [the product argument](RISE_PRODUCT.md), with subscript $e$ denoting a product over the two endpoints. Define
$$
g_i=\gcd(X_i,Y_i),\quad a_i=X_i/g_i,\quad b_i=Y_i/g_i,\quad
u_i=\gcd(g_i,b_i),\quad w_i=\gcd(g_i^2,b_i),\quad d_i=w_i/u_i.
$$
Write
$$
g_e=g_-g_+,\quad a_e=a_-a_+,\quad
A=a_0a_e,\quad U=u_-u_+,\quad v=u_0,\quad d=d_-d_+,\quad
t=\frac{2(M-N)}{g_0g_e},\quad T=N^2-1 .
$$
Here $g_0g_e$ divides twice the gap since only the two endpoints can share a prime and their gcd divides 2. Thus $t$ is a positive integer. At most one endpoint can have a rise at 2, since if both are even one upper endpoint has valuation one. Thus $w_-,w_+$ are coprime. Also $d_i=\gcd(g_i,b_i/u_i)$, so $d\mid U$. Matching and $M>N$ force a rise in the center, hence $v\ge2$. If $N$ is even then $M$ is even and $t$ is even, since $g_e$ is odd and $g_0\mid M-N$.

Reduction of the gap identity gives
$$
 2b_i\prod_{j\ne i}a_j=2A+t\prod_{j\ne i}X_j .
$$
With $W=2A-t$ this gives $v\mid W$ and $U\mid 2(A+t)$. Subtracting $tX_i^2$ gives the more precise relation
$$
 w_i\mid W-3itN .
$$
As $v\mid N$ and $\gcd(v,w_i)=1$ at the endpoints, this strengthens the earlier combined divisibility to
$$
 Ud\,v^2\mid W^2-9t^2N^2 .
$$
For each endpoint the combination $2(W-3itN)+3tX_i^2$ equals the **same** integer $P=4A+t+3tN^2$. Thus $Ud\mid P$. Since $Ud\mid U^2$, put
$$
 Z=tP-4(A+t)^2=3t^2 T-4A(A+t),\qquad \epsilon=\gcd(3,v).
$$
We now have
$$
\boxed{\epsilon a_e Ud\mid Z.} \tag{1}
$$
Indeed $Ud\mid Z$ and $a_e$ divides both $T$ and $A$. At odd primes $a_e$ and $Ud$ are coprime by reduction at each position and the endpoint spacing. If both are even, the endpoint rising at 2 has lower valuation one, while the other endpoint has lower valuation $r'\ge2$ and upper valuation one. Hence $\nu_2(a_e)=r'-1$, $\nu_2(Ud)\le2$, and both terms of $Z$ are divisible by $2^{r'+1}$. Finally, if $3\mid v$ then $3\mid N$ and $3\mid W$, whence $3\mid A+t$ and $3\nmid a_eUd$. This proves (1).

## 2. Why the auxiliary integer cannot vanish

If $Z=0$, then $L=2A/t+1$ satisfies $L^2=3N^2-2$. It is a positive integer since its square is integral. Reduction modulo 4 forces $N,L$ odd. Using $A g_0g_e=NT$,
$$
 M-N=\frac{NT}{L-1}=\frac{N(L+1)}3,\qquad 3M=N(L+4).
$$
Every prime of $L+4$ other than 3 divides $M$ and hence $N$. It must then divide 18 by the square identity. As $L+4$ is odd, $L+4=3^k$. For $k\ge3$ the integer $3N^2=3^{2k}-8\cdot3^k+18$ has 3-adic valuation two, impossible. For $k\le2$ and $N\ge3$ the only possibility is $N=3,M=9$. The right entries 4 and 10 have different supports.

## 3. Two endpoint bounds

Write $E_L=\prod_{i=\pm1,p}p^{(s-Lr)_+}$, with the positive part taken separately at each occurrence. Prime by prime,
$$
 X_i^2u_i^3\mid g_i^5,\qquad E_3=\frac{M^2-1}{g_eUd},
 \qquad E_{3+\delta}\ge E_3/d^\delta\quad(\delta\ge0).
$$
For the first assertion use $2r\le5s$ at a fall and $u_i\mid g_i=X_i$ locally at a rise. For the second, $g_iw_i=\gcd(Y_i,X_i^3)$. For the third, at any prime with $s>3r$ we have $\nu_p(d_i)=r$. In particular
$$
 g_e\ge T^{2/5}U^{3/5},\quad g_0\ge N^{2/5}v^{3/5},\quad
 a_e\le(T/U)^{3/5},\quad a_0\le(N/v)^{3/5}.
$$
Since $M^2-1>(M-N)^2$, we obtain
$$
 E_{3+\delta}>\frac{t^2g_0^2 g_e}{4Ud^{1+\delta}}
 \ge \frac{t^2 v^{6/5}T^{2/5}N^{4/5}}{4U^{2/5}d^{1+\delta}}. \tag{2}
$$

**Positive sign.** If $Z>0$, then $a_eUd\le Z<3t^2T=3t^2a_e g_e$. By (2),
$$
 E_{3+\delta}>\frac{g_0^2}{12d^\delta}.
$$
For $\delta=0$ this exceeds $N^{4/13}$ when $N\ge32$, since $v\ge2$ and $32^{4/5-4/13}2^{6/5}>12$. For $\delta=1/3$, use $d\le U\le T<N^2$ to get $E_{10/3}>N^{2/15}2^{6/5}/12>1$ for $N\ge2^{18}$, using $2^{54}>12^{15}$.

**Negative sign.** If $Z<0$, then $A>tN/2$ because $N^2+2N<3(N^2-1)$ for $N\ge3$. Consequently $|Z|<4A(A+t)<7A^2$ (and $<6A^2$ for $N\ge4$). Use $N\ge4$ below. Dividing (1) by $a_e$ now gives
$$
 U^{8/5}d < \frac6\epsilon T^{3/5}(N/v)^{6/5}.
$$
For $\delta=0$ or $1/3$, let $h=(7+5\delta)/13$. Since $d\le U$, we have $U^{2/5}d^{1+\delta}\le (U^{8/5}d)^h$. Substitution in (2) gives
$$
 E_{3+\delta}>
 \frac{t^2 v^{6(1+h)/5}\epsilon^h}{4\cdot6^h}
 T^{(2-3h)/5}N^{(4-6h)/5}. \tag{3}
$$
For $\delta=1/3$, $h=2/3$ and the right side is $(tv)^2\epsilon^{2/3}/(4\cdot6^{2/3})$. If $tv\ge4$ it exceeds one. Otherwise, by parity, $t=1,v=3$ and $\epsilon=3$, giving $9/(4\cdot2^{2/3})>1$.

For $\delta=0$ the right side of (3) is
$$
 N^{4/13}\frac{t^2 v^{24/13}\epsilon^{7/13}(1-N^{-2})^{1/13}}{4\cdot6^{7/13}} .
$$
The coefficient exceeds one for $N\ge32$. Indeed $t^2 v^{24/13}\epsilon^{7/13}$ is at least the minimum of $4\cdot2^{24/13}$, $3^{31/13}$ and $5^{24/13}$ according as $N$ is even, $v=3$ or $v$ is odd and at least five. This proves the claimed quantitative bound.

## 4. Checking the small cases

The case $N=3$ cannot be a match since $M+1$ and $M-1$ would be powers of two differing by two, hence 4 and 2. For $N\ge4$ only the positive sign still needs a finite check. Suppose $E_{10/3}=1$. From the positive-sign estimate with $g=g_0$, $a=a_0$,
$$
 g^6<12^3 (N^2-1),\qquad N^2 v^3\mid g^5 .
$$
Thus $gv^3<12^3$, giving $g<216$. Also $a^2\mid(g/v)^3$ and $\gcd(a,v)=1$. These restrictions with $v\mid g$, $v\ge2$ and $N=ga\ge3$ leave 21 center triples. All primes of $b_0=M/g$ divide $v$ by matching. Moreover $M\le1+(N-1)^4$ follows from $(M-1)^3\mid(N-1)^{10}$. The [first check](check_endpoint_lift.py) enumerates these $b_0$ with $\gcd(g,b_0)=v$, $\gcd(a,b_0)=1$, $b_0>a$. It tests the two divisibilities $Y_i^3\mid X_i^{10}$ and $X_i^2\mid Y_i^5$ at each endpoint. None of the 362 candidates survive. The script also tests the algebra on 198,400 arbitrary pairs, including the overlap at 2. Those sample tests are separate from the proof.

The [direct audit](audit_endpoint_lift.py) uses no gap filters. For $3\le N<2^{18}$ it builds every possible $M-1$ by assigning each prime of $N-1$ an exponent from $\lceil 2r/5\rceil$ through $\lfloor10r/3\rfloor$. Of 19,792,085 choices with $M>N$, only $(3,9)$ passes $N^2\mid M^5$ and the condition that all primes of $M$ divide $N$. It fails at the right endpoint.

Run with Python 3, assertions enabled, from the repository root.

~~~sh
python3 check_endpoint_lift.py > /tmp/ep-lift.out
diff -u check_endpoint_lift.log /tmp/ep-lift.out
python3 audit_endpoint_lift.py > /tmp/ep-direct.out
diff -u audit_endpoint_lift.log /tmp/ep-direct.out
~~~

[First log](check_endpoint_lift.log) · [Direct log](audit_endpoint_lift.log)

## 5. Scope

This still permits a large rise at only one of the endpoints, as well as large rises at both. It does not treat arbitrary falls or settle #850. OpenAI ChatGPT (Codex, GPT-6) developed the proposed argument and ran the checks under Mateo Cebrián Fraile's direction. Independent mathematical review is pending.
