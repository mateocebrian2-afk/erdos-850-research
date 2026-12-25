# Two prime-power ratios when one prime is fixed

25 December 2026 · Erdős #850 · Proposed results for review

For positive starts $x<y$, put $X_i=x+i$ and $Y_i=y+i$ for $0\le i\le2$. At two distinct positions let
$$
 R=Y_j/X_j=p^a,\qquad U=Y_i/X_i=q^b,
$$
where $p,q$ are distinct primes and $a,b$ are positive. We impose no ordering on the primes. In a match the corresponding sets of prime divisors agree at all three positions. Write $v=\nu_p(X_j)$ and $w=\nu_q(X_i)$.

**Main consequences for matches.** Fix either prime. There are only finitely many matches with $a<4v$ **or** $b<4w$, even as the other prime ranges over all primes. Section 2 gives an explicit bound for their **number**, independent of the height of the other prime. It does not give a search limit for that prime.

More generally, along any infinite sequence of distinct matches with $p$ fixed,
$$
 b\longrightarrow\infty,\qquad
 \frac{\log(x+2)}{\log U}\longrightarrow0,\qquad
 \frac va\longrightarrow0,\qquad \frac wb\longrightarrow0.
$$
Thus any fixed positive lower bound on either fraction leaves only finitely many matches with one base fixed. Section 3 proves this by a separate argument that also treats small fixed exponents. The unrestricted two-power problem remains open.

## 1. A bound for the exponents in terms of the opposite primes

Here and below logarithms are natural. Put $X=X_i$, $h=j-i$, so $X_j=X+h$. The exact identity and a comparison of logarithms give
$$
 R=\frac{XU+h}{X+h},\qquad
 0<\delta=|a\log p-b\log q|<2/x. \tag{1}
$$
Indeed $t\mapsto\log(1+(y-x)/t)$ has derivative of absolute value less than $1/t$. Given the ratios and positions, $X=h(R-1)/(U-R)$ determines the starts. The larger ratio always occupies the smaller position.

We first work under just
$$
 p,q\ge11,\qquad a,b\ge5,\qquad x\ge\tfrac12\max(R,U)^{1/4}. \tag{2}
$$
This suffices for either shortfall in a match, by [the two-power reduction](TWO_POWER_DEFICIT.md). For example if $a<4v$, the positions are odd endpoints, $v\ge11$, $p\ge11$, $q\equiv1\pmod8$, $a>3.9v$ and $b\ge5$. Also $x\ge p^v-2$, $R\le p^{4v}/p$, and $U/R<1+2/x<2$. The roles may be exchanged. This application uses the earlier proposed computer-assisted bound. The proof under (2) itself uses no search.

Set $s=a/\log q$, $t=b/\log p$ and $z=\max(s,t)$. We claim
$$
 \boxed{a<11000\log q,\qquad b<11000\log p.} \tag{3}
$$
Use [Michel Laurent, Acta Arithmetica 133 (2008), Corollary 2 and Table 1, p. 328](https://www.impan.pl/shop/en/publication/transaction/download/product/82485#page=4), with $m=10$, $D=1$, $A_1=p$, $A_2=q$. The bases are multiplicatively independent and their positive logarithms exceed 1. The normalized parameter is $s+t$. Thus
$$
 \log\delta\ge-25.2\log p\log q\,\max(10,\log(s+t)+0.38)^2.
$$
From (1) and (2), $\delta<4\exp(-z\log p\log q/4)$. As $4\log4/(\log11)^2<1$,
$$
 z<1+100.8\max(10,\log(2z)+0.38)^2.
$$
At $z=11000$ the maximum is below $10.4$ and the right side is below $10904$. The ratio of the right side to $z$ is decreasing thereafter, since $\log(2z)+0.38>2$. This proves (3). In particular the previously obtained odd order $b=\operatorname{ord}_{p^v}(q)$ when $a<4v$ is now also bounded by $11000\log p$.

## 2. Counting without a height bound

Fix $p$ in (2), put $B=\lfloor11000\log p\rfloor$ and define
$$
 C(B)=40+2^{32}\,9^3\log(6B)\log(9\log(6B)).
$$
The number of start pairs satisfying (2) with the two ratios at the endpoints is at most
$$
 \boxed{\frac{B(B+1)}2 C(B).} \tag{4}
$$
Multiply by three if all unordered position pairs are allowed. For matches with either shortfall, the endpoints are forced, so (4) applies as written. In particular (4) is $O((\log p)^2\log\log p\log\log\log p)$ as $p\to\infty$.

For each $5\le b\le B$ write $a=bn+r$, $0\le r<b$. Fix $b,r$ and put $W=p^n$, $\xi=p^{r/b}$. By (1) and (2), $\delta<4q^{-b/4}<1$. Using $|e^u-1|\le2|u|$ for $|u|\le1$,
$$
 |q-\xi W|\le 2q\delta/b <2q^{-1/4},\qquad q>W/2.
$$
The latter follows from $\xi\ge1$ and $\delta/b<1/5$. If $W\le\max(2p,2^{32})$ then $0\le n\le9$ since $11^{10}>2^{32}$ and $p^2>2p$. For each such $n$ there are at most four possible integers $q$.

Otherwise $W>2^{32}$ gives
$$
 |\xi-q/W|< 2\cdot2^{1/4}W^{-5/4}< W^{-9/8},\qquad |W|_p=W^{-1}.
$$
Apply [Bugeaud and Evertse, On two notions of complexity of algebraic numbers, Corollary 5.2, p. 9](https://arxiv.org/pdf/0709.1560#page=9) to the integer vector $(q,W)$. Use $S_1=\varnothing$, $S_2=\{p\}$, $f_\infty=9/8$, $f_p=1$ and $\varepsilon=1/8$. The degree of $\xi$ is at most $b$ and its absolute multiplicative height is $p^{r/b}\le p$ by the height power rule. Thus $W>\max(2H(\xi),2^{4/\varepsilon})$. The theorem covers these vectors by at most $C(B)-40$ rational lines. Each line contains at most one such vector, because $q$ and $W$ are coprime and both positive.

There are at most $\sum_{b=1}^B b$ choices of $(b,r)$. For given $p,b,r,q,W$ the ratios and their ordering are fixed. Equation (1) determines at most one start pair for each unordered position pair. This proves (4). The covering theorem counts lines without locating them.

## 3. Why the exponent of the varying base must grow

The following argument is independent of Laurent's estimate and the exponent searches. It uses only two positions.

**Lemma.** Let $S$ be a fixed finite set of primes and fix $b\ge2$. Suppose $R>1$ is an integer with prime divisors in $S$, $U=t^b$ for an integer $t\ge2$, and $t\mid X$. Then there are only finitely many start pairs.

**Proof.** Fix the two positions. If infinitely many pairs exist, we can pass to a sequence with $t\to\infty$, since for bounded $t$, (1) bounds $R$ and each ratio pair fixes the starts. Write
$$
 X=At,\qquad R=cZ^b,\qquad \alpha=c^{1/b}
$$
where $Z$ is a positive integer supported on $S$ and each prime exponent of $c$ is less than $b$. There are finitely many such $c$, so fix one along a subsequence. By (1),
$$
 \frac{\alpha AZ}{X}=\frac{R^{1/b}}{t}
 =\left(\frac{1+h/(XU)}{1+h/X}\right)^{1/b}
 =1-\frac{h}{bX}+O_b(X^{-2}+(XU)^{-1}).
$$
The expansion follows by Taylor's formula near 1 with $|h|\le2$. We have $R/U\to1$ and $X\le2(R-1)$ by the nonzero integer difference in (1). Thus $X=O_b(U)$, and
$$
 X-\alpha AZ-h/b=O_b(1/X+1/U)=O_b(1/X). \tag{5}
$$
In particular the sup norm of $\mathbf u=(X,AZ,1)$ is $O_b(t^b)$.

At infinity take the three independent forms $u_1-\alpha u_2-(h/b)u_3,u_2,u_3$. At each prime in $S$ take the three coordinate forms, with $|\ell|_\ell=1/\ell$. By (5) their combined product of absolute values at $\mathbf u$ is bounded by
$$
 \ll_b \frac{AZ}{X}\prod_{\ell\in S}|X|_\ell|AZ|_\ell
 \le \frac{AZ}{X}\frac{1}{Z}=\frac1t
$$
up to a constant, since $Z$ is supported on $S$. This is at most $\|\mathbf u\|^{-1/(2b)}$ for sufficiently large $t$.

By [Schlickewei's Subspace Theorem, as stated in Bilu, Astérisque 317 (2008), Theorem 2.3](https://www.numdam.org/item/AST_2008__317__1_0/), infinitely many vectors on the sequence satisfy a single nontrivial rational relation $d_1X+d_2AZ+d_3=0$. Dividing by $AZ$ and passing to the limit gives $d_1\alpha+d_2=0$. If $d_1=0$ then all coefficients vanish. Hence $\alpha$ is rational and the exponents in $c$ force $c=1$.

Now (5) makes the integer $A(t-Z)$ tend to $h/b$. This is possible only for $b=2$, $h=2s$ with $s=\pm1$, and eventually $A=1$, $Z=t-s$. The identity in (1) would require $(t+2s)(t-s)^2=t^3+2s$, whereas the left side equals $t^3-3t+2s$. This is impossible. $\square$

**The exponent one in matches.** We include this elementary check to keep the qualitative argument independent of the earlier computations. For $b=1$ the bounded primes $q\le11$ yield only finitely many pairs by (1). Suppose $q>11$. By support equality $X=Aq$. Since $R-q=-h(q-1)/(Aq+h)$ is a nonzero integer, we have $Aq+h\le2(q-1)$ and $A\le2$. Also $Aq+h$ divides $h(A+h)$ by multiplying $h(q-1)$ by $A$. As $Aq+h>8$, necessarily $h=-A$, $R=q+1$, and $X=Aq$, $Y_i=Aq^2$.

Let $u=k-i$ at the third position. The gcd of $Aq+u$ and $Aq^2+u$ divides $u(A+u)$ by multiplying the second by $A$ and reducing modulo the first. The possible pairs $(A,u)$ are $(1,1),(1,-2),(2,-1)$. For $(1,-2)$ the lower entry is odd and the gcd divides 2. For $(2,-1)$ the gcd is 1. Both contradict support equality. For $(1,1)$ the gcd divides 2, whereas $q^2+1>2$ has valuation one at 2 and hence has an odd prime divisor. This also fails.

**Application to matches.** Fix $p$. We have $q\mid X$ by support equality. The preceding check and the lemma with $S=\{p\}$ show that only finitely many matches have $b$ below any prescribed constant. In particular $b\to\infty$ along any sequence of distinct matches.

For clarity, Laurent's estimate now applies without (2) by taking $P=\max(1,\log p)$ and $T=\max(1,\log q)$ as the two logarithmic height parameters. From (1),
$$
 \log x < \log 2 +25.2 PT\max(10,\log(a/T+b/P)+0.38)^2.
$$
Since $a\log p\le b\log q+2$, the normalized parameter is $O_p(b+1)$ and $T/\log q\le1/\log2$. Consequently
$$
 \frac{\log(x+2)}{\log U}\ll_p \frac{1+\log^2(b+1)}b\longrightarrow0.
$$
Also $\log R/\log U\to1$ by (1). Finally $p^v,q^w\le x+2$ gives the two asserted limits. This proves qualitative finiteness for any fixed positive relative threshold.

## Scope

The fixed-base lemma gives finiteness for bounded companion exponents. Neither this lemma nor the explicit count for shortfalls rules out an individual match. In particular an infinite family with both primes growing is not excluded. The estimates and application were developed with OpenAI ChatGPT (Codex, GPT-6) and await independent mathematical review.
