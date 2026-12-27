# Erdős #850 | Returning the valuation to the third position

27 December 2026 · Proposed partial results for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed the argument and ran the checks. Independent mathematical review is pending.

## 1. Results

Let $M>N\ge3$, $X_h=N+h$, $Y_h=M+h$ and suppose $X_h,Y_h$ have the same prime divisors at $h=-1,0,1$. Use

$$
g_h=\gcd(X_h,Y_h),\quad F_h=\frac{Y_h}{\gcd(X_h^2,Y_h)},\quad
T=\frac{2(M-N)}{g_{-1}g_0g_1},\quad
y=\log\log M,\qquad H=\frac{y^2}{\log y}.
$$

All logarithms are natural and the estimates concern sufficiently large $M$. The quotient $T$ is integral since each gcd divides $M-N$ and only the endpoints can share a factor, at most 2.

**Endpoint theorem.** For the two endpoints, with no restriction on the primes or their exponents,

$$
\boxed{\log(F_{-1}F_1)\ \ge\
\frac6{13}\log T+\left(\frac{795}{5044}-o(1)\right)H.} \tag{1}
$$

The coefficient of $H$ here is about $0.15761$. In particular at least one endpoint has $\log F_h \ge (3/13)\log T+(795/10088-o(1))H$. The earlier proposed coefficient in [the common-difference bound](../gap-height/README.md) is $11/112$, about $0.09821$, for any pair. The new input for (1) is a second primitive triple which carries large exponents from all four groups at once.

**Any pair.** Fix $i<j$, let $k$ be the remaining shift and put $Z=F_iF_j$, $n=X_k$, $m=Y_k$. For an integer $w\ge2$ write

$$
s_M(w)=\max\left(0,\max_{p\mid w}\frac{\log(\nu_p(w)/p)}{y}\right).
$$

Then the following refinement holds for all three choices, including the consecutive pairs.

$$
\boxed{\log(Z^2\operatorname{rad}(Z)/T^2)\ \ge\
\left(\frac{33}{112}+(s_M(n)-s_M(m))^2-o(1)\right)H.} \tag{2}
$$

Here $\operatorname{rad}$ takes the product of the distinct primes. The added square measures the imbalance between the largest values of multiplicity divided by prime on the two sides at $k$. Section 6 gives further restrictions at the limiting coefficient. Section 7 explains precisely which three-term identities are available from the forms used here.

We assume neither the abc conjecture nor the existence of an infinite family. Neither (1) nor (2) gives an explicit height cutoff, a fixed positive power of $M$, or a solution of #850.

## 2. Inputs and notation

We use the reductions and threshold lemma of [the preceding note, §§2–5](../gap-height/README.md). Their analytic inputs are [Hector Pasten, *The largest prime factor of n² + 1 and improvements on subexponential ABC*, Theorems 2.1 and 2.5](https://arxiv.org/pdf/2312.03566#page=3), in particular the Evertse–Győry approximation bound and the bound on products of exponents for primitive triples. We state the parts needed here.

Let $\Delta=M-N$, $d=j-i$, $g=g_k$, $R=\Delta^2/(Y_iY_j)$, $J=1-R$ and

$$
a_h=X_h/g_h,\quad b_h=Y_h/g_h,\quad c_h=g_h/\gcd(g_h,b_h).
$$

For $h=i,j$ and the other index $h'$ set $A_h=ZX_h^2/Y_h$. Comparing valuations and then expanding $X_h=Y_h-\Delta$ gives

$$
\begin{gathered}
c_hY_h=F_h g_h^2,\qquad \operatorname{rad}(a_h)\mid c_h,\qquad
A_h=F_{h'} c_h a_h^2,\\
T^2g^2 c_i c_j=4ZR<4Z,\qquad
1\le A_j-A_i=dZJ<8ZN/M.
\end{gathered} \tag{3}
$$

In particular $dZR$ is integral. Write $G=\gcd(A_i,A_j)$, $U=A_i/G$, $V=A_j/G$, $D=V-U$. We have $G\le2Z$, $g<2\sqrt Z$, $N>M/(8Z)$, and

$$
\rho=\operatorname{rad}(UDV)\le
\frac{8 Z^2\operatorname{rad}(Z)}{T^2g^2}. \tag{4}
$$

It suffices for (1) and (2) to work along sequences with $L=\log(16Z)=O(H)$. Indeed $T^2<4Z$, so $\log Z-(6/13)\log T\ge (10/13)\log Z-O(1)$ and $Z^2\operatorname{rad}(Z)/T^2>Z/4$, while $s_M(n),s_M(m)\le1+o(1)$. Under this reduction each $w$ in the list

$$
\mathcal W=(n,m,U,V)
$$

has $\log w=\log M+O(L)$ and $\log\operatorname{rad}(w)=O(H)$ by (3), (4) and matching at $k$. Pass to subsequences so each $s_M(w)$ tends to a limit $s_w\in[0,1]$ and each of the following limits exists.

$$
\ell=\lim\frac{\log Z}{H},\quad \tau=\lim\frac{\log T}{H},\quad
P=\lim\frac{\log g}{H},\quad C=\lim\frac{\log(c_i c_j)}{H}.
$$

For $0<u<1$ put

$$
f_w(u)=\frac{\log y}{y}\#\{p:\nu_p(w)>\exp(uy)\}.
$$

The two real estimates of the preceding note give

$$
\liminf(f_n(u)+f_m(u))\ge1-u,\qquad
\liminf(f_U(u)+f_V(u))\ge1-u. \tag{5}
$$

For the first one use $|\nu_p(n/m)|\le\max(\nu_p(n),\nu_p(m))$. An absolute difference above the threshold forces at least one exponent above it, so we may count $n$ and $m$ separately. This uses the approximation to $n/m$ in §3 of the preceding note, before passing to the product $nm$.

The local implication of its equation (6) is as follows. Suppose $p$ may vary, $\log p=O(y)$, $w\in\mathcal W$ and $\beta\ne0$ has degree at most two and absolute logarithmic height $O(H)$, with an embedding into $\mathbb Q_p$. If

$$
\nu_p(1-w/\beta)\ge p\exp((b-o(1))y),\qquad 0<b\le1,
$$

then $\liminf f_w(u)\ge b-u$ for $0<u<b$. Indeed $w/\beta$ has positive height eventually. The crucial local norm is $p$. Finally for any pairwise coprime positive $B_1+B_2=B_3$ we use

$$
\sum_{p\mid B_1B_2B_3}\log\nu_p(B_1B_2B_3)
\le (8/3+\epsilon)\log\operatorname{rad}(B_1B_2B_3)+O_\epsilon(1). \tag{6}
$$

## 3. All twelve directed transfers

For two distinct slots $w,w'$ of $\mathcal W$, we claim

$$
\liminf f_{w'}(u)\ \ge\ (s_w-u)_+,\qquad z_+=\max(z,0). \tag{7}
$$

Assume $s_w>0$ and choose a maximizing prime $p$ of $w$. Then $E=\nu_p(w)=p\exp((s_w+o(1))y)$, $\log p=O(y)$ and $E$ dominates every fixed power of $H$. A positive constant factor on $E$ does not change $s_w$ in this assertion.

Take $a=h-k$, $b=h'-k$ for the two shifts other than $k$. We use

$$
n^2-2nm+Jm^2-R(a+b)m-Rab=0,\qquad A_h/Z=2n-Jm+a+Rb. \tag{8}
$$

These follow from $(m-n)^2=R(m+a)(m+b)$. The value $R=1/2$ can be excluded for large matches. Any odd prime of $m$ would divide $\Delta$ and be coprime to both $Y_i,Y_j$, contradicting $2\Delta^2=Y_iY_j$. Thus $n,m$ would be powers of two by matching, whereas $n/m=1-1/\sqrt2+O(1/M)$ would lie strictly between $1/4$ and $1/2$.

**From $n,m$ to $U,V$.** These four directions are exactly the individual transfers of [§5 of the previous note](../gap-height/README.md), using the maximizing prime of the specified source just chosen. The argument there requires only that the source valuation be $p\exp((s_w+o(1))y)$ and does not require the other valuation to be smaller.

**Between $n$ and $m$.** At a prime of $n$ the polynomial $Jm^2-R(a+b)m-Rab$ vanishes modulo $p^E$ after multiplication by $dZ$. At a prime of $m$ use $n^2-Rab$ in the same way. Their discriminants before clearing denominators are $R[R(a-b)^2+4ab]$ and $4Rab$. Both are nonzero since $0<R<1$ and the shifts are $-1,1$ or of the same sign. Both constant terms are nonzero.

For clarity, a quadratic $Q$ after clearing denominators has integer coefficients of height $O(L)$, and for the target $w'$ we have $\nu_p(Q(w'))\ge E$. Some root $\beta$ satisfies $\nu_p(w'-\beta)\ge E/2-O(L)$. If this root were outside $\mathbb Q_p$, local conjugation would give the same estimate for the other root, forcing valuation at least $E-O(L)$ on the nonzero discriminant. Its logarithmic size is $O(L)$, an impossibility. Thus $\beta$ gives a degree-one place even for $p=2$. Its height is $O(L)$ and $\beta\ne0$, so $\nu_p(1-w'/\beta)\ge E/2-O(L)$ as required.

**From $U,V$ back to $n,m$.** Suppose $w=A_h/G$ for $h=i$ or $j$. Since $Y_h A_h=Z X_h^2$, we get $\nu_p(n+a)\ge E/2-O(L)$. This gives the rational target $-a$ for $n$. Substituting $n=-a$ into the left side of (8) gives the factorization

$$
(m+a)(Jm+a-Rb).
$$

After clearing denominators its valuation is at least $E/2-O(L)$. Therefore $m$ is within valuation $E/4-O(L)$ of $-a$ or $(Rb-a)/J$. Both are nonzero rationals of height $O(L)$ since the only possible obstruction $R=a/b=1/2$ has been excluded. Passing to relative error costs at most $O(L)$ in valuation.

**Between $U$ and $V$.** Use the exact difference $D$ as the target for $V$ at a prime of $U$, and $-D$ for $U$ at a prime of $V$. Its height is $O(L)$. This completes (7).

## 4. What the return adds for every pair

Reorder $n,m$ as $w_1,w_2$ so that $s=s_{w_1}\ge t=s_{w_2}$. Put $v=\max(t,s_U,s_V)$. We claim

$$
P\ge \frac{(1-s)^2+(s-t)^2}{2},\qquad C\ge\frac{(1-v)^2}{2}. \tag{9}
$$

For each prime of $w$ we have $\log p\ge\log\nu_p(w)-s_M(w)y$. In particular the portion of the exponent count above $s_w$ is paid for by $\log p$. More precisely, for any fixed $\delta>0$ the sum of $\log p$ over the primes counted above $s_w+\delta$ is at least

$$
H\int_{s_w+\delta}^1 f_w(u)\,du
$$

eventually, taking an empty interval as zero. Each such prime divides $g$ for $w=n,m$, and no prime is counted on both sides at a fixed positive threshold since $\log g=O(H)$. Apply Fatou's lemma and let $\delta$ decrease to zero. On $[s,1]$ use (5) for both together, and on $[t,s]$ use (7) for $w_2$ alone with source $w_1$. This gives the first bound of (9).

In the same way primes counted for $U,V$ above $v+\delta$ are distinct and divide $c_i c_j$. Indeed $A_h=F_{h'}c_h a_h^2$, $\log(F_{h'}c_h)=O(L)$ and $\operatorname{rad}(a_h)\mid c_h$. Using (5) on $[v,1]$ proves the second bound of (9).

Write $I(s)=\tfrac12+\tfrac12(2s-1)_+^2$. The integrated counts of the last pair have lower limit at least $I(s)$ by (5), (7) and the integral of $\max(1-u,2s-2u)$. Each prime of exponent $e$ contributes $\min(1,\log(e)/y)$ to the unscaled integral. Applying (6) to $U+D=V$ and then (4) and (9) yields

$$
\liminf \frac{\log(Z^2\operatorname{rad}(Z)/T^2)}H
\ \ge\ \frac38 I(s)+(1-s)^2+(s-t)^2 .
$$

Since $\frac38 I(s)+(1-s)^2$ has minimum $33/112$ at $s=11/14$, this proves (2). In particular the return adds a squared imbalance even when the pair is consecutive.

## 5. One more primitive triple for the endpoints

Put $B=4Z$ and $W=4ZR=T^2g^2c_i c_j$. For any pair we have the exact identity

$$
(B-W)b_k=(B+W)a_k+2T c_i c_j a_i a_j+(i+j-2k)\,W/g. \tag{10}
$$

To see this use

$$
\frac{X_i X_j}{\Delta}
=(1+1/R)\Delta-2m-(i+j-2k)
=\frac{2a_i a_j}{Tg}.
$$

Substitute $\Delta=m-n$ and multiply by $W/g$. Now choose $i=-1,j=1,k=0$. The last summand in (10) disappears. Define

$$
B_1=(B+W)a_k,\qquad
B_2=2T c_i c_j a_i a_j,\qquad
B_3=(B-W)b_k.
$$

All are positive, with $B_1+B_2=B_3$. Divide the three entries by their common gcd $K$ and denote their resulting product by $P_0$. Since $\gcd(a_k,b_k)=1$, we have $K\mid(B+W)(B-W)$, so $\log K=O(L)$. By matching, (3) and $\operatorname{rad}(a_h)\mid c_h$,

$$
\operatorname{rad}(P_0)
\le 2(B+W)(B-W)T g c_i c_j
\le \frac{128 Z^3}{Tg}. \tag{11}
$$

For every fixed $0<u<u'<1$, a prime counted at $u'$ for any of $n,m,U,V$ occurs to exponent above $\exp(uy)$ in $P_0$ eventually. For $n,m$ this costs at most $\log_2(gK)=O(L)$ in the exponent, where $\log_2$ here denotes the base-two logarithm. For $U,V$ the exponent in $a_i$ or $a_j$ is at least half the source exponent minus $O(L)$ by (3), with a further loss at most $O(L)$ from $K$. There is no double counting. The primes of $U,V$ in question are distinct by coprimality and divide the corresponding lower endpoints. The center is coprime to both lower endpoints and $n,m$ have the same support. No prime can occur above $u'$ in both $n,m$ since $\log g=O(H)$.

Define $f_{P_0}$ by the same normalized count as in §2. It follows from (5), (7) and $u'\downarrow u$ that

$$
\liminf f_{P_0}(u)\ \ge\
\max(1-u,2s-2u)+\max(1-u,s+v-2u).
$$

For the second maximum, $w_2$ sees $w_1$ with parameter $s$, and $w_1$ sees a different source with parameter $v$. Integrating using $\int_0^1\max(1-u,c-2u)\,du=(1+(c-1)_+^2)/2$ for $0\le c\le2$, applying Fatou’s lemma and (6) to the divided triple, then using (11), gives

$$
3\ell-\tau-P\ \ge\
\frac38\left(1+\frac{(2s-1)_+^2+(s+v-1)_+^2}{2}\right). \tag{12}
$$

We also have $\ell\ge 2\tau+2P+C$ by (3). Since $t\le v$, put

$$
\begin{aligned}
J_0&=(1-s)^2+(s-v)_+^2,\\
F(s,v)&=\frac18+\frac{(2s-1)_+^2+(s+v-1)_+^2}{16}+\frac{J_0}{6},\\
G_0(s,v)&=J_0+\frac{(1-v)^2}{2}.
\end{aligned}
$$

Using (9) in the two inequalities gives $\ell\ge\tau/3+F$ and $\ell\ge2\tau+G_0$. Take the weighted mean with weights $12/13$ and $1/13$ to get

$$
\ell\ge \frac6{13}\tau+\frac{12F(s,v)+G_0(s,v)}{13}.
$$

The last fraction is convex and differentiable on the whole plane, since the square of a positive part is convex and differentiable. At $(s,v)=(67/97,64/97)$ all three expressions inside positive parts are strictly positive. In a neighborhood the fraction is

$$
\frac34 s^2-\frac9{26}sv-\frac{21}{26}s
 +\frac{17}{52}v^2-\frac5{26}v+\frac12.
$$

Both partial derivatives vanish at the stated point, so the value $795/5044$ there is a global minimum. This proves (1) by subsequences. The weights provide a convenient rational certificate. No optimality claim about the strongest possible bound is needed.

## 6. What remains at the old coefficient

Suppose for some pair $\log Z/H\to11/112$. It must be a consecutive pair by (1). From §4 both $s_M(n)$ and $s_M(m)$ must tend to $11/14$. By (7), every one of $n,m,U,V$ then satisfies

$$
\liminf f_w(u)\ge 11/14-u\qquad (0<u<11/14).
$$

Thus even outside any fixed prime set each of the four groups has at least $(11/14-u-o(1))y/\log y$ distinct primes with multiplicity changes greater than $\exp(uy)$. Here the groups are the decreases and increases at $k$ and the decreases at $i$ and $j$. For $n,m$ subtract the common exponent in $g$. For $U,V$ pass to $a_i,a_j$ as in §5. In both steps use a slightly higher threshold first to absorb the losses. This is a necessary pattern for a hypothetical sequence, with no assertion of existence.

The unweighted counts alone allow a symmetric limiting profile. Setting all four parameters equal to $s=11/14$ and each $f_w(u)$ formally equal to $\max((1-u)/2,s-u)$ meets all the pairwise lower bounds (5) and (7). It gives $P=(1-s)^2/2$ at the lower end of (9), and the sum of the $U,V$ integrals is $I(s)$. Taking $C=(1-s)^2/2$ leaves $2P+C<11/112$. This example concerns the inequalities alone. The extra arithmetic relation (10) is what improves the endpoint coefficient.

## 7. A limitation of the three-term construction

For a consecutive pair $i+j-2k=\pm3$, so (10) has a fourth term. We give a separate, computer-assisted check of the scope of this obstruction. Nothing in §§1–6 depends on this check.

Consider three-term homogeneous identities built from the following five binary forms, displayed in the affine coordinate $z=\Delta/Y_i$, with $a=i-k$, $b=j-k$, $d=b-a$.

$$
\begin{aligned}
P_m&=bR-az^2,& P_n&=bR-az^2-dRz,\\
Q&=z^2-R,& L_i&=z-1,& L_j&=z-R .
\end{aligned}
$$

The first three have degree two, the last two degree one. Indeed $Y_i=dR/Q$ and

$$
m=P_m/Q,\quad n=P_n/Q,\quad
A_i=dZR L_i^2/Q,\quad A_j=dZ L_j^2/Q,\quad
a_i a_j=-dTg L_iL_j/(2Q).
$$

For rational $0<R<1$ with $R\ne1/2$, the five forms are squarefree and pairwise coprime. This follows by substitution at $0,1,R$ and the roots of $Q$, by $P_m-P_n=dRz$, and by the nonzero discriminants of the quadratics. They have eight distinct roots altogether, all finite.

**Claim within this family.** After cancellation of common factors and permutation, the only linear dependence between three distinct monomials of equal weighted degree in the five forms is the triple $Q,L_i^2,L_j^2$ and, for $k=0$ only, the additional triple $P_m,P_n,L_iL_j$. The coefficients in the linear dependence may depend on $R$.

Here is why the check is finite. In a relation with three nonzero coefficients, any factor occurring in two monomials must also divide the third. After cancellation the monomials $F,G,J$ are pairwise coprime of some common degree $e>0$. The polynomial $F'G-FG'$ is nonzero and has degree at most $2e-2$. It vanishes to order at least $r-1$ at every root of multiplicity $r$ in $FGJ$, using the relation to replace one of $F,G$ at the roots of $J$. Hence $3e-8\le2e-2$, or $e\le6$. For odd $e$ each of the three monomials would need a linear factor, but only two are available.

For $e=2,4,6$ the [checker](check.py) enumerates respectively 13, 70 and 176 disjoint triples per choice of shifts. For each triple it takes the gcd in $\mathbb Q[R]$ of all three-row minors of the coefficient matrix in $z$. The identically zero gcd gives exactly the triples stated. For every other gcd the checker finds no rational root in the open unit interval. The computation uses exact polynomial arithmetic.

The test also controls identities at individual matches along our sequence when degrees stay bounded and the nonzero rational coefficients have logarithmic height $o(\log M)$. Indeed after substitution of $R$ and clearing denominators, a nonzero polynomial in $z$ obtained this way would have integer coefficients of size $M^{o(1)}$. The rational-root theorem would force the reduced denominator of $z$ to be at most $M^{o(1)}$, while the actual denominator is $Y_i/g_i=M^{1/2+o(1)}$ by (3). Thus any such relation eventually has to be a polynomial identity at the given $R$. This argument concerns just the indicated monomials. It leaves open constructions with additional factors or more terms.

## 8. Reproduction

Run `python3 check.py` in this directory with Python 3 and SymPy. The [log](check.log) records the exact identity checks, quadratic optimization, finite divisibility tests and the rank computation of §7. The checks do not certify the analytic estimates or the external theorems.
