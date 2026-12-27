# How much endpoint growth can a few primes carry?

26 December 2026 · Erdős #850 · Proposed partial results for independent review

Let $M>N\ge2^{27}$ be the centers of two triples with matching prime supports. Write $X_i=N+i$, $Y_i=M+i$ for $i=-1,0,1$. Assume $X_i\mid Y_i^3$ at every position and $M\mid N^3$. For a prime at position $i$ let $r=\nu_p(X_i)$ and $s=\nu_p(Y_i)$. Put
$$
U=\frac{(M-1)^3}{N-1},\qquad V=\frac{(M+1)^3}{N+1},\qquad
C_i=\frac{\gcd(X_i,Y_i)^3}{X_i}\quad(i=\pm1).
$$
All logarithms are natural unless a base is shown. For a finite prime set $S$, write $[a]_S=\prod_{p\in S}p^{\nu_p(a)}$ for the part of an integer $a>0$ supported there. The critical regime means a hypothetical sequence with $N\to\infty$ and $\log_N M\to5/3$. The [argument in PR 79, §5](https://github.com/mateocebrian2-afk/erdos-850-research/blob/2000619095d720fee555fbf1c7c79116b02a1f07/MULTIPLICITY_INTEGRAL.md) would force that regime for every unbounded sequence under these assumptions. We state it explicitly here so that the new arguments can be checked separately.

## 1. Main claims

**Fixed primes.** In the critical regime, for every fixed finite $S$,
$$
\boxed{[N^8(N^2-1)^3(M^2-1)^3]_S\le N^{4+o(1)}.} \tag{1}
$$
In particular $[UV]_S\le N^{4+o(1)}$ whereas $UV=N^{8+o(1)}$. Thus at most half the logarithmic size of the two quotients together can come from $S$. This is a joint statement. The estimate alone allows concentration on one side.

More concretely, for every fixed $L\ge1$ put
$$
E_{\bar S}(L)=\prod_{i=\pm1}\prod_{p\notin S}p^{(s-Lr)_+},\qquad u_+=\max(u,0).
$$
We obtain
$$
\boxed{E_{\bar S}(L)\ge N^{4/3-o(1)}.} \tag{2}
$$
The same lower bound holds for growing $L$ when $L\log(2(D-4))=o(\log N)$, with $D$ defined below. The proof is ineffective.

**Moving primes.** Suppose a fixed number $k\ge1$ of primes, allowed to vary, contains all the primes with $s>Lr$ at the two endpoints, for some fixed $L\ge1$. Then
$$
\log D\gg_{k,L}\left(\frac{\log N}{\log\log N}\right)^{1/(k+1)}. \tag{3}
$$
In particular the exponent is $1/3$ for one exceptional prime per endpoint. Section 5 gives an explicit inequality including the contribution from any omitted primes. If the reduced fraction $U/V$ itself involves only two primes, a stronger square-root bound holds in section 6. These two hypotheses differ because small changes can still introduce many primes into $U/V$.

## 2. Inputs and a rational function

From [CENTER_DESCENT.md](CENTER_DESCENT.md) and [ENDPOINT_SUPPORT.md](ENDPOINT_SUPPORT.md), write $M/N=a/b$ in lowest terms, $h=N^3/(M b^4)$, $e=2(a-b)^3/(N^2-1)$, $d=(e-2b^3)/a$ and $D=d^2h$. We use
$$
\begin{gathered}
1\le h\le D,\qquad 100004<D<4\max(M^3/N^5,N^5/M^3),\\
N^2<V<U<N^5,\qquad 0<\log(U/V)<3/N,\qquad \gcd(U,V)\le4.
\end{gathered}
$$
By [ENDPOINT_WEIGHTS.md, §2](ENDPOINT_WEIGHTS.md), $C_{-1}C_1\mid 4(D-4)^2$. In the critical regime $D=N^{o(1)}$ and $D\to\infty$ by the support growth result. Substitution also gives
$$
D=\frac{4((M-N)^3-N^3(N^2-1))^2}{N M^3(N^2-1)^2}. \tag{4}
$$

**Nonvanishing in the critical regime.** Every fixed nonzero rational polynomial in $N,M$ vanishes only finitely often on such a sequence. Otherwise pass to one irreducible curve containing infinitely many points. The denominator in (4) is nonzero there at the points in question, and $D$ is nonconstant on the curve since $D\to\infty$. Its function field has transcendence degree one, so $N$ is algebraic over $\mathbb Q(D)$. After clearing denominators we have a polynomial relation in $N$ with coefficients in $\mathbb Q[D]$ and nonzero leading coefficient. Eventually that coefficient does not vanish. The ordinary root bound gives $N\le O((1+D)^c)$ for a fixed $c$, contradicting $D=N^{o(1)}$. This argument also handles a constant coordinate. Consequently fixed rational functions that are nonzero formally cannot vanish infinitely often where defined.

## 3. Six integers and the Subspace Theorem

Use the following six rational functions, first formally in two independent variables $N,M$ and then at the matching points:
$$
F_1=(N-1)^4,\quad F_2=(N+1)^4,\quad F_3=U,\quad F_4=V,\quad
F_5=(N^3/M)^3,\quad F_6=M^3/N.
$$
All are integers at the points of interest, each of size $N^{4+o(1)}$. We prove
$$
\prod_{p\in S} p^{\max_j\nu_p(F_j)}\le N^{4+o(1)}. \tag{5}
$$
The finiteness and fixed choice of $S$ are essential to this proof.

### 3.1. Dimension over the field of rational functions in D

Let $K=\mathbb Q(D)$ with $D$ as in (4), and let $d_m$ be the dimension over $K$ of the span of all monomials of total degree at most $m$ in the six functions, including 1. For $m\ge1$,
$$
m+1\le d_m\le120m-35.
$$
Indeed $D$ depends nontrivially on $M$ over $\mathbb Q(N)$, so $F_1$ is transcendental over $K$. For the upper bound multiply by $(NM^3(N^2-1))^m$. The resulting polynomials have total degree at most $12m$. Over $K$ they satisfy the degree-ten relation (4) after clearing denominators, in the sense that all multiples of this relation vanish under evaluation in $\mathbb Q(N,M)$. Subtracting the dimension of its multiples of degree at most $12m$ gives $\binom{12m+2}{2}-\binom{12m-8}{2}=120m-35$.

Write $T_m=\sum_{j=0}^{m-1}d_j$. For any $\epsilon>0$ there are arbitrarily large $m$ with $m d_m\le(2+\epsilon)T_m$. Otherwise $T_{m+1}>(1+(2+\epsilon)/m)T_m$ eventually. Multiplication of these factors gives $T_m\gg m^{2+\epsilon}$, contradicting $T_m=O(m^2)$.

Fix such an $m$. Let $W_{j,l}$ be the **rational** span of the same degree-at-most-$j$ monomials times $D^a$, $0\le a\le l$, and let $b_j=\dim_{\mathbb Q} W_{j,l}$. For fixed $j$, $b_j=(l+1)d_j+O_j(1)$. For the lower bound multiply a $K$-basis chosen from the monomials by each $D^a$. For the upper bound express all the monomials in that basis and clear a single common denominator in $D$. The resulting coefficient degrees are bounded in terms of $j$, so adding the powers of $D$ increases the degree only to $l+O_j(1)$. With $T=\sum_{j<m}b_j$, choose $l$ sufficiently large that $m b_m\le(2+2\epsilon)T$. Both $m$ and $l$ are fixed before evaluating any forms.

### 3.2. Different bases at different places

At infinity choose a basis of $W_{m,l}$ by successively extending a monomial basis along $W_{0,l}\subseteq\cdots\subseteq W_{m,l}$, starting with 1. Its evaluations give a primitive integer vector $\mathbf x$ with $\|\mathbf x\|_\infty\le N^{4m+o(1)}$. With $b_{-1}=0$, the product of its archimedean coordinates in absolute value is at most
$$
N^{4\sum_{j=0}^m j(b_j-b_{j-1})+o(1)}
=N^{4(m b_m-T)+o(1)}.
$$

Suppose (5) fails by some fixed amount $\delta>0$ in the exponent infinitely often. Pass to a subsequence on which the maximizing index $i(p)$ is fixed at each $p\in S$. At that prime use instead the descending chain
$$
W_{m,l}\supseteq F_{i(p)}W_{m-1,l}\supseteq\cdots
\supseteq F_{i(p)}^m W_{0,l}.
$$
Each space at depth $j$ has dimension $b_{m-j}$ since multiplication by a nonzero rational function is injective. Start with the deepest space and extend outwards, selecting from its indicated monomial generators at each step. Each vector selected at depth $j$ evaluates to an integer divisible by $F_{i(p)}^j$. The sum of the depths is $T$. Express this basis in the archimedean basis to get fixed independent linear forms with rational coefficients. Their product in $p$-adic absolute value is at most $p^{-T\nu_p(F_{i(p)})}$.

Taking $\epsilon<\delta/16$, the product over all places including infinity is bounded by
$$
N^{4(m b_m-T)-(4+\delta)T+o(1)}
\le N^{(8\epsilon-\delta)T+o(1)}.
$$
This is at most $\|\mathbf x\|_\infty^{-\eta}$ for some fixed $\eta>0$ eventually. Apply [Schlickewei's p-adic Subspace Theorem, Evertse, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf#page=1) with as many forms as variables at each place. The vectors lie in finitely many proper rational subspaces. One of these would give a fixed nontrivial rational linear combination of the archimedean basis vanishing infinitely often. This contradicts section 2 and proves (5).

## 4. Counting overlaps and removing fixed primes

The product of the six integers equals $N^8(N^2-1)^3(M^2-1)^3$. We can pass from the maximum in (5) to the product because
$$
\frac{\prod_j F_j}{\prod_{p}p^{\max_j\nu_p(F_j)}}\ \mid\
2^{12}h^3(C_{-1}C_1)^2. \tag{6}
$$
In the denominator here the product is over **all** primes. Indeed:

* At the center the two orders are $3(3r-s)$ and $3s-r$. Their minimum is at most $3(4\min(r,s)-r-s)=3\nu_p(h)$.
* At an endpoint the orders are $4r$ and $3s-r$. Their minimum is at most $2(3\min(r,s)-r)=2\nu_p(C_i)$.
* The center is disjoint from both endpoints. Only 2 can occur at both endpoints. If so, one has $s=1$, hence $r\le3$, and the two orders there sum to $3r+3\le12$. Drop that side at 2 and apply the endpoint estimate on the other side.

The right side of (6) is $N^{o(1)}$, so (5) proves (1). In fact
$$
\log [UV]_S \le (4+o(1))\log N-8\log[N]_S-4\log[N^2-1]_S.
$$
For $p\notin S$, at each endpoint,
$$
3s-r\le \frac{3L-1}{2}(3\min(r,s)-r)+3(s-Lr)_+.
$$
Therefore
$$
N^{4-o(1)}\le \frac{UV}{[UV]_S}
\le (C_{-1}C_1)^{(3L-1)/2} E_{\bar S}(L)^3.
$$
This gives (2) also for the stated moving threshold. In particular at least one of the two endpoints must supply $N^{2/3-o(1)}$ of excess outside $S$, with the endpoint allowed to depend on the pair. Another consequence is $[N]_S\le N^{1/2+o(1)}$. If $[N]_S\ge N^\gamma$ along a subsequence for some fixed $\gamma>0$, then each of $U,V$ separately has part outside $S$ at least $N^{8\gamma-o(1)}$. Indeed each has size $N^{4+o(1)}$ and its part in $S$ is bounded above by $[UV]_S$. Applying the same local inequality separately, each endpoint then supplies at least $N^{8\gamma/3-o(1)}$ of excess outside $S$.

## 5. A finite inequality for primes that can vary

Here and in section 6 we need only the finite hypotheses at the beginning, without the critical limit. Write $X=\log N$, $Y=\log(2(D-4))$. For any finite set $S$ of $k$ primes, even one chosen after seeing the pair, define
$$
n=k+1,\quad P=\prod_{p\in S}\log p,\qquad
T=2^{n+27}n^{3n+9}3^n P.
$$
For any $L\ge1$ we have
$$
\boxed{X<2T\log(6T)\big((3L-1)Y+3\log E_{\bar S}(L)\big).} \tag{7}
$$
This gives an effective but much smaller fraction than (2) for fixed $S$.

To prove it, write $U/V=\alpha\prod_{p\in S}p^{z_p}$ by taking out the full signed exponents $z_p$ on $S$. The logarithmic height of a positive rational is the logarithm of the larger reduced numerator or denominator. The height of $\alpha$ is at most $\log(UV/[UV]_S)$ and thus at most $Z=(3L-1)Y+3\log E_{\bar S}(L)$ by the local inequality above. In particular $Z>1$ and $|z_p|<5X/\log2<8X$.

Apply [Bugeaud, *Effective simultaneous rational approximation to pairs of real quadratic numbers*, Theorem 2.1, pp. 355–356](https://doi.org/10.2140/moscow.2020.9.353) ([journal PDF](https://msp.org/cnt/2020/9-4/moscow-v9-n4-s.pdf#page=8)). The linear form is $\log(U/V)$, strictly between zero and $3/N$. Use field degree one, bases $p$ followed by $\alpha$, coefficients $z_p$ followed by 1, and logarithmic height parameters $3\log p$ and $3Z$, respectively. These dominate the heights, $\mathrm e$ times the absolute real logarithms and 1. The theorem requires a nonzero form and a nonzero final coefficient, allowing $\alpha=1$ and also zero earlier coefficients. Its normalized parameter may be taken as
$$
B'=3+3X/Z,\qquad
\frac1{3\log p}+\frac{|z_p|}{3Z}\le B'.
$$
The theorem gives
$$
0.9X<X-\log 3<
2^{n+26}n^{3n+9}\log(3)\,3^n P Z\log B'.
$$
Thus $w=X/Z<T\log(3+3w)$. Since $T>1$, at $w_0=2T\log(6T)$ we have $3+3w_0<(6T)^2$. The function $w-T\log(3+3w)$ is increasing from $w_0$ onwards and positive there. This proves (7).

Take $S$ to consist of the primes with some $s>Lr$. Then $E_{\bar S}(L)=1$. Every odd such prime divides $R$ in the notation of [ENDPOINT_SUPPORT.md](ENDPOINT_SUPPORT.md), hence divides $D-4$. Therefore $\sum_{p\in S}\log p\le Y$ and, for $k>0$, $P\le (Y/k)^k$. It follows that $X\ll_{k,L}Y^{k+1}\log(2Y)$, proving (3) since $Y=O(X)$. The same asymptotic conclusion holds for **at most** $k$ exceptional primes by taking the finite union over smaller cardinalities, including the empty set. In particular, if $\log D=o((\log N/\log\log N)^{1/3})$, at least three primes must exceed each fixed factor $L$ eventually.

## 6. Only two primes after reducing U/V

First, $U/V$ is never a proper rational power under our hypotheses. It is not a square by the [Pell square-class obstruction](PELL_SQUARECLASS_THEOREM.md), since multiplying $U/V$ by $(N^2-1)(M^2-1)$ gives a rational square. A cube would make $(N+1)/(N-1)$ a rational cube. After dividing by $\gcd(N+1,N-1)$, the two positive integer cubes would differ by one or two, which is impossible. For a prime exponent $g\ge5$, write $U/V=(a'/b')^g$ in lowest terms with $a'>b'$. Then $b'^g\le V<N^5$, giving $b'<N$ and $U/V-1\ge g/b'>3/N$, a contradiction.

If the reduced fraction involves only two distinct primes, both its numerator and denominator exceed one since $\gcd(U,V)\le4$ and $V>N^2$. Thus $U/V=p^a/q^b$ for distinct primes and positive coprime exponents. Put $H_p=\max(1,\log p)$ and similarly for $q$. We obtain
$$
\boxed{X<12000 H_p H_q\le 6300Y^2.} \tag{8}
$$
In particular fixing even one prime prevents this configuration from persisting in the critical regime, since the other logarithm is at most $Y=o(X)$ there.

Use the [Laurent–Mignotte–Nesterenko estimate as stated by Heuberger, Pethő and Tichy, Theorem 2.3](https://me.aau.at/~cheuberg/publications/pdf/quartic.pdf#page=6) on $a\log p-b\log q$. The primes are multiplicatively independent and the real field degree is one. Put $w=X/(H_pH_q)$. From $p^a,q^b<N^5$ we have $a/H_q+b/H_p\le10w/\log 2<15w$. Therefore
$$
0.9w<24.34\max\{\log(15w)+0.14,21\}^2.
$$
This fails at $w=12000$ since $24.34\cdot21^2<10800$. The maximum squared divided by $w$ decreases from there, as is seen by differentiating each branch. Finally $H_p+H_q\le Y/\log2$, since the odd primes divide $D-4$. The arithmetic-geometric mean inequality finishes (8).

## 7. Checks and open cases

Run with Python 3 and SymPy, assertions enabled.

~~~sh
python3 check_prime_concentration.py > /tmp/check_prime_concentration.out
diff -u check_prime_concentration.log /tmp/check_prime_concentration.out
~~~

[Script](check_prime_concentration.py) · [Expected output](check_prime_concentration.log)

These checks cover the rational identity, clearing degrees, dimension arithmetic, sample local overlaps, and numerical inequalities. The proof of the limiting dimension argument and the applications of the cited theorems require mathematical review.

The fixed-set conclusion does not exclude two varying primes with sufficiently large logarithms. A large enough subpower value of $D$ remains compatible with (3) and (8). No general solution of #850 is claimed.

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the checks under Mateo Cebrián Fraile's direction. Independent mathematical review is pending.
