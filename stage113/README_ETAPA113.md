# Stage 113 — How much simultaneous lifting is enough?

Partial results on [Erdős #850](https://www.erdosproblems.com/850). A match means $0<x<y$ and equality of the prime sets of $x+i$ and $y+i$ separately for $i=0,1,2$. Write

$$
X=x+1,\quad Y=y+1,\quad P=X^3-X,\quad
\frac uv=\frac{y-x}{P},\quad (u,v)=1,\quad D=|u-v|,\quad E=2u+v .
$$

There are three different conclusions about the two families of congruences in [Stage 112](../stage112/README_ETAPA112.md).

* **Local compatibility.** The central and reverse tests can hold simultaneously at arbitrarily large height. Even the three quadratic rows can be represented at any prescribed finite precision on every prime of the lower triple. Section 2 specifies exactly which tests are covered.
* **A uniform exclusion.** Transferring the same exponent between divisors of $u$ and the lifting moduli eliminates a class of steps with no height cutoff. This includes an infinite family where the reverse quadratic at 11 keeps lifting indefinitely.
* **An exact criterion.** With the actual prime supports, the product of two partial moduli controls a single integer error. Above the threshold in Section 3, the two tests are sufficient to recover a match. A separate logarithmic estimate bounds the required exponents for each step.

**Open point.** There is no proof here that the exact criterion fails for every reduced step. None of the local examples gives a solution of #850.

## 1. Excluding a family that passes arbitrarily deep reverse tests

For $j\ge0$ put

$$
p=60521+146432j,\qquad u=332865+805376j,\qquad m=5201+12584j.
$$

**Theorem.** If $p$ is prime and $m$ is squarefree, no match has step $u/1$. Nevertheless for all $N,B\ge0$ there is some $i\ge B$ such that $t=(u-1)^{10i}$ satisfies

$$
t\equiv1\pmod u,\qquad t^2+u(t+1)\equiv0\pmod{11^N}.
$$

See [contrast113](Contrast113.lean), [Family113](Family113.lean) and [Local113](Local113.lean). The integer $t$ may depend on $N$. The full congruence system of Stage 112 includes other tests.

### Proof of exclusion

Here $D=64m$, $E=11p$, $13\mid u$, $u\equiv65\bmod512$, $m\equiv1\bmod8$, and $p\equiv9\bmod16$. The branch $Y\mid4X^3$ would imply $31u<v$ by Stage 112. In the other branch we need a prime $q$ with $\nu_q(D)=2a>0$ and $\nu_q(X)=a$. Only $q=2,\ a=3$ is possible. Its unit-square test passes since $u\equiv m\equiv1\bmod8$.

Both endpoint multipliers $A=y/x$ and $C=(y+2)/(x+2)$ are integers greater than one. They have disjoint prime supports in $11p$ and each is 1 modulo $u$. By $X\equiv8\bmod16$ and $u$ odd,

$$
A=1+uX(X+1)\equiv9,\qquad C=1+uX(X-1)\equiv9\pmod{16}.
$$

One endpoint must be a power $11^e$. Its residue modulo 13 forces $12\mid e$, since 11 has order 12 there. This gives $11^e\equiv1\bmod16$, a contradiction.

### Why the reverse quadratic survives

We have $u\equiv115\bmod121$. For $F(t)=t^2+u(t+1)$ start at $t=1$ and replace $t$ by $t+3F(t)$. The factor multiplying $F(t)$ is $1+3(2t+u)+9F(t)$, divisible by 11 as long as $t\equiv1\bmod11$. Also $D^{10}\equiv23\bmod121$. The lifting lemma [digitProbe113](DigitProbe113.lean) supplies a power of this base in every class $1\bmod11$ at precision $11^N$, with exponent above any given bound. These powers are 1 modulo $u$.

Already $D^{40}\equiv89\bmod121$ passes the reverse first-digit test with $d=L=1$ and $11\parallel E$. The first example is $j=0$. The independent checks below find 117 admissible indices for $0\le j<1000$.

### Why this family is infinite

This paragraph is written mathematics. Let $W=146432=2^{10}\cdot11\cdot13$. Consider primes $p\le T$ in the reduced class $60521\bmod W$. Here $m=(11p-3)/128$ is coprime to $2,3,11,13$. Each remaining prime $\ell$ with $\ell^2\mid m$ puts $p$ in one reduced class modulo $W\ell^2$ by the Chinese remainder theorem.

For $\ell\le(\log T)^2$, the [Siegel–Walfisz theorem, Harper's notes, p. 11](https://warwick.ac.uk/fac/sci/maths/people/staff/harper/elementarymethodsnotes2.pdf#page=11) applies uniformly since $W$ is fixed. Sum with a logarithmic error saving greater than 4. Relative to the primes in the original progression the union removes at most

$$
\sum_{\ell\ge5\ \mathrm{prime}}\frac{1}{\ell(\ell-1)}+o(1)\le\frac14+o(1).
$$

For larger $\ell\ll\sqrt T$, counting integers costs $O(T/(\log T)^2+\sqrt T)$ in total. Thus infinitely many of these primes yield squarefree $m$. The proportion just obtained is relative to this particular prime progression.

### General transfer between moduli

Say a prime $l$ has a common exponent for $(s,M;r,t)$ if $l\equiv r^i\bmod s$ and $l\equiv t^i\bmod M$ for some $i\ge0$. Assume

$$
r^i\equiv r^j\pmod s\quad\Longrightarrow\quad t^i\equiv t^j\pmod M .
$$

If every prime of $nd$ has a common exponent, multiplying the representations gives $n\equiv d\bmod s\Rightarrow n\equiv d\bmod M$. This works for arbitrary products and denominators. See [transfer113](Transfer113.lean).

* For $s\mid u$ and a central prime power $q^a\parallel X$ with $q\nmid u$, take $M=q^{a+1}$. Each endpoint needs a prime of $vE$ lacking a common exponent. They must be distinct when $X$ is even. This follows by applying the transfer to the reduced endpoint ratios and using the first nonzero digit of the two quadratics.
* In the reverse direction there is a prime $q$ and an $a>0$ with $q^a\mid E$ and $q^{a+1}\mid E$ exactly when $q=3$. For that same choice, every such transfer with $M=q^{a+1}$ requires a prime of $vD$ dividing $X$ that lacks a common exponent. See [two113 and reverse113](Coupled113.lean).

In particular [exclude113](Family113.lean) rules out **every** step with $v\le31u$, $13\mid u$, $D=64m$ with $m$ squarefree, and at most one prime of $vE$ outside the powers of 11 modulo $208=13\cdot16$. This includes $p=7273+13312j,\ u=40001+73216j,\ v=1$ whenever $p$ is prime and $625+1144j$ is squarefree.

## 2. A limitation of lifting on the initial prime set

[allProbe113](AllProbe113.lean) proves the following quantifier order. For **every** depth $h$ and bound $B$ there exist $k,e,f,u>B$. Put $x=55,\ X=56,\ v=1$, and

$$
A=3192u+1,\qquad Z=3135u+1=2^k,\qquad C=3080u+1.
$$

These actual polynomial values obey all the quadratic identities, including $A+C=2(Z+u)$ and $AC=Z^2+u(Z+1)$. The following properties hold simultaneously.

1. $\nu_2(u-1)=6$, $49u\equiv(u-1)/64\bmod8$, $A\equiv1+56u\bmod64$, $C\equiv1-56u\bmod64$, and both differences from 1 have valuation 3.
2. For **each** $r=11,19$ we have $r\parallel E$, $Z\equiv1\bmod ur$, $r^2\nmid Z-1$, and $(2+u)Z+u\equiv1\bmod r^2$.
3. $11^h\mid A$, $19^h\mid C$, and modulo $(55\cdot56\cdot57)^h$ one has $A\equiv11^e$ and $C\equiv19^f$. The representatives therefore preserve the quadratic identities at this precision.
4. Yet $47\mid A$ and $47\nmid55$. In the putative pair $Y=56\cdot2^k$ we have $y=55A$, so the left endpoint has an extra prime.

The proof uses lifting of the exponent and counting in a finite residue ring. A unit $a$ with $\nu_p(a-1)=b>0$ (at least 2 for $p=2$) realizes every class $1\bmod p^b$ at arbitrary finite depth, even for exponents restricted to multiples of a fixed $p$-unit. [PairProbe113](PairProbe113.lean) combines two targets. [PowersProbe113](PowersProbe113.lean) uses $2^{180},11^6,19^{30}$, preserves the conditions at $3,5,7$ and adjusts the central exponent at 47.

The missing constraint can be detected without factoring $A$ or $C$. From $2^k=3135u+1$ one gets $13\mid u$ by reducing powers of 2 modulo 95 and 13. Since $19\equiv11^{11}\bmod208$, **any** product $11^e19^f$ agreeing with either endpoint modulo 16 fails to be 1 modulo $u$ by [products113](Block113.lean). This explicitly separates local compatibility from a single exponent assignment working also at the primes of $u$.

## 3. Reconstruction from two partial moduli

Use positive integers $d,L,n,Q,H,g$. The preliminary data in [Test113](Model113.lean) require

$$
(d,n)=1,\quad v=dL,\quad n=d+uH,\quad Q=L+u(n+d)g^2,\quad
\operatorname{rad}(dn)\mid g,\quad \operatorname{rad}(LQ)\mid H.
$$

We also screen for $\operatorname{rad}(n)\mid D$ and $\operatorname{rad}(Q)\mid E$, as proved necessary in Stage 112. For divisors $a\mid n,\ b\mid Q$, test

$$
dQ\equiv u\pmod a,\qquad n^2g^2\equiv1\pmod b.
$$

These use the actual multipliers. The second test keeps the square $g^2$ and works at 2 without dividing by $n+d$.

**Exact criterion** ([main113](Main113.lean)). A match at the given primitive step exists if and only if there are such data passing both tests with

$$
d^2g^2\le ab,\qquad LH<ab.
$$

Indeed $n$ and $Q$ are coprime since every prime of $Q$ divides $H$ and $(n,H)=1$. The common signed error is

$$
R=d^2g^2-1-LH=n^2g^2-1-QH,\qquad
dQ-u=uR+n(L+udg^2).
$$

Since $(n,u)=1$, the congruences say exactly $a\mid R$ and $b\mid R$. Both $d^2g^2-1$ and $LH$ are in $[0,ab)$, forcing $R=0$. The algebraic lemma [join113](Join113.lean) holds even with $g^2$ replaced by an arbitrary positive $z$. Full moduli always suffice since $nQ>d^2g^2$ and $nQ>LH$. Conversely every match supplies the data with $g=\gcd(X,Y)$ and passes at full moduli.

For sufficiency set $X=dg,\ Y=ng$. Then $X^2-1=LH$, $Y^2-1=QH$, and $Y-X=uHg$. The central supports agree by the first radical condition. Any prime of either endpoint product divides $H$, so it also divides $Y-X$. This preserves the individual positions, including at the shared prime 2. Finally $v(Y-X)=uX(X^2-1)$. See [recover113](Recover113.lean).

### Simultaneous linear conditions at all depths

Put $J=2v+u$, $T_0=0,\ T_1=1,\ T_{k+2}=JT_{k+1}-vET_k$ and

$$
A_k(t)=T_{k+1}(t-d)+dET_k.
$$

For every $M\mid Q$ a single positive representative $t\equiv n\bmod M$ works for all $m\mid M$ and all $k\ge0$. It can be taken to divide $D^{\varphi(MB)}$ with $B=u\operatorname{rad}(L)(d\operatorname{rad}(d))^2$. Besides $t\equiv d\bmod u\operatorname{rad}(L)$ and $Lt+u\equiv v\bmod(d\operatorname{rad}(d))^2$, it satisfies

$$
M\mid Lt^2+u(t+d),\qquad m\mid A_k(t)\ \Longleftrightarrow\ m\mid L^k H^{k+1}.
$$

For $3\nmid m$ one may replace $H$ by $E$ on the right, and $T_{k+1}$ is a unit modulo $m$. The key identity is $A_k(n)\equiv(n-d)(L(d-n))^k\bmod Q$. It follows by the recurrence and $d^2Q=Ln^2+u(n+d)$. See [LucasDual113](LucasDual113.lean), [TransferDual113](TransferDual113.lean) and [mainDual113](MainDual113.lean).

The size inequality

$$
u g^2\gcd(Q,LH^2)<JQ
$$

follows by bounding the gcd by $JuH+dE$ and expanding. Since $g\ge6$ for a match, if $2v\le35u$ there is some $q\mid Q$ with $b=\nu_q(L)+2\nu_q(H)<\nu_q(Q)$. With $a=\nu_q(H)$ the same representative can be chosen with $\nu_q(A_1(t))=b$, $q^{b+1}\mid A_2(t)$ and $q^{b+1}\mid Lt^2+u(t+d)$. This includes $q=3$. See [GapDual113](GapDual113.lean) and [FiniteDual113](FiniteDual113.lean).

## 4. The branch $Y\mid4X^3$

Now let $G_i=\gcd(x+i,y+i)$ and $d_i=(x+i)/G_i$. For $\{i,j\}=\{0,2\}$ we obtain

$$
d_i>1,\qquad G_j<12d_i^2,\qquad (x+i)G_j<8d_i^2 X.
$$

In particular both endpoints have a decrease in multiplicity, at distinct primes $p,q$, with $p^2\mid x,\ q^2\mid x+2$ and $pq\mid\gcd(v,y-x)$. This excludes the branch for $v=1$ or a prime power, and whenever either endpoint divides its upper counterpart.

Write $sX^3=kY$ with $s=1$ if possible and $s=4$ otherwise. The integer $\gcd(X^2-1,y-x)$ divides both $k-s$ and $n-d$. With $A=d_i$ and $x+i=AG_i$, the key bound is $\min(k,n)\le 2sAX$. Otherwise $An=Ad+w(X\pm1)$ for some $w<d$, and $n\mid sX^2$ gives $n\mid s(Ad\pm w)^2$ with the corresponding sign. But $0<s(Ad\pm w)^2\le4sA^2d^2<n$ by $n>2sAX$ and $d^2 n\le sX^2$. Use $G_iG_j\mid2\gcd(X^2-1,y-x)$, omitting 2 for odd endpoints. The separate lower bounds from two distinct primes in each endpoint rule out $A=1$. See [CoreSlow113](CoreSlow113.lean), [LiftSlow113](LiftSlow113.lean) and [MainSlow113](MainSlow113.lean).

[ExactSlow113](ExactSlow113.lean) gives further constraints on the actual numerator $n$. There are positive $r,t$ such that

$$
4g^2=nr,\quad 4(v-u)=nt,\quad d^3r=4+tH,\quad 4L=t+ud^2r,
$$
$$
\operatorname{rad}(d)^2\mid r,\quad \gcd(L,H)\mid td+4u,\qquad
t^2u^3r(X^2-1)^2<64L^5 .
$$

## 5. A finite exponent bound depending only on $E$

The arithmetic work in Sections 1–4 uses no logarithmic estimate. This section uses an external result. Write $\lambda(w)=\lfloor\log_2 w\rfloor$, $s=\omega(E)$ and set

$$
W=4\cdot30^{s+4}(s+1)^5(1+\lambda(E))\prod_{p\mid E}(1+\lambda(p)),\quad
A=3W+\lambda(E)+10,\quad K=A(2\lambda(A)+8).
$$

Then **$y+2<2^K$**, so one can restrict Section 3 to $u\ne v$ and

$$
n\mid D^K,\quad Q\mid E^{2K},\quad n<2^K,\quad Q<2^{2K}.
$$

The other data are determined by $d\mid v$ and $n$ if they exist. Compute $L=v/d$, $H=(n-d)/u$, $g^2=(1+LH)/d^2$, and $Q=L+u(n+d)g^2$. Check integrality, positivity, the exact square and the stated conditions. This is a finite decision procedure per step, with very large constants.

### Justification of the external input

Use [Bugeaud, Luca, Mignotte and Siksek, *Almost Powers in the Lucas Sequence*, §8.2, Theorem 3, real case](https://irma.math.unistra.fr/~bugeaud/travaux/Lneqayp25.pdf#page=16) for Matveev's estimate. Suppose $a,b,c,d,w,m$ are positive, all primes of $ab$ divide $E$, $c,d\le E$, $a,b<2^m$, and

$$
0<\Lambda=\frac{ad}{bc}-1<\frac{2}{w}.
$$

Express $1+\Lambda$ using primes of $E$ to their signed exponent differences and the single rational factor $d/c$. Omit trivial factors. There is at least one base, at most $s+1$ bases and every absolute exponent is at most $m$. Over $\mathbb Q$ the height parameters may be taken as $1+\lambda(p)$ for each prime and $1+\lambda(E)$ for the rational. With $h$ bases, the published lower bound gives

$$
-\log\Lambda<1.4\cdot30^{h+3}h^{4.5}(1+\log m)\prod_i A_i.
$$

Since $1.4/\log2<4$ and $1+\log m\le2+\lambda(m)$, we get $\lambda(w)\le1+W(2+\lambda(m))$. This is precisely the hypothesis **logInput113**. Its deduction from the paper is outside Lean.

For the two reduced endpoint ratios $a/c=y/x,\ b/d=(y+2)/(x+2)$, one has $\Lambda=2(y-x)/(x(y+2))$, so use $w=x$. Stage 112 puts the primes of $ab$ in $E$ and makes $c,d$ divisors of $v$. Taking $m=3(\lambda(x)+2)+\lambda(E)+1$ gives $y+2<2^m$ from the step equation. Thus $m\le A(2+\lambda(m))$ and $m\le K$ by elementary inversion. The reduction and the finite criterion with this explicit input are proved in [Size113](Size113.lean), [Height113](Height113.lean) and [Finite113](Finite113.lean).

For perspective, $K=E^{o(1)}$ as $E\to\infty$. Indeed $(s+1)!\le E$ gives $s=O(\log E/\log\log E)$. The product in $W$ is at most $(1+(\log_2 E)/s)^s$ by AM–GM for $s>0$. Taking logs gives $\log W=o(\log E)$, and the same follows for $K$. In particular the step height must eventually exceed every fixed power of $\log(y+2)$ along any unbounded sequence of matches. This asymptotic observation is written mathematics.

## 6. Verification and scope

With Lean and Mathlib v4.24.0, leanc, Mathlib and its packages on LEAN_PATH, and Python 3.10+ run from stage113

~~~sh
python3 verify113.py
python3 check113.py
~~~

The default [verifier](verify113.py) follows 276 earlier modules and 26 new ones. The [recorded run](verification.log) used --prebuilt for earlier dependencies, compiled all 26 new modules afresh in an isolated directory, checked 39 signatures and audited all 47 new public theorems. Only propext, Classical.choice and Quot.sound, or subsets, occurred. The verifier rejects unexpected axioms and warnings in the new modules. The published logarithmic bound is an explicit hypothesis only in height113 and finite113. The infinitude argument in Section 1 and the asymptotics in Section 5 are outside the kernel.

[check113.py](check113.py) uses a separate digit-by-digit lift and CRT construction up to depth 96, checks all 144 mixed exponent classes modulo 12, tests the reconstruction identity on 610,787 algebraic inputs, and checks the subprogression through index 999 with lifting at 11 through depth 32. The 2,138 exact identities in the [log](check113.log) refer to the algebraic test without the match support hypotheses. These computations supply no input to Lean.

**Remaining problem.** A universal exclusion must control the support of both actual multipliers in Section 3. One concrete target is to force an incompatible exponent assignment simultaneously at primes of $u$ and at both lifting moduli, even when several primes on either side fail the single common-exponent test.
