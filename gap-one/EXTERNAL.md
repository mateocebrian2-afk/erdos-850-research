# Primes outside both triples in a family of auxiliary integers

This argument uses [Pastén, Theorems 2.1 and 2.5](https://arxiv.org/pdf/2312.03566#page=3), with the published valuation-product exponent $8/3$. It works when both Pell indices are one and requires no assumption about either index.

## 1. Statements

Let $M>N\ge3$ be integer centers with $X_h=N+h$ and $Y_h=M+h$ having the same prime divisors at $h=-1,0,1$. Take consecutive shifts $i<j$, with $k$ the remaining endpoint. Put
$$
\begin{gathered}
x=\log M,\qquad y=\log x,\qquad H=y^2/\log y,\qquad \Delta=M-N,\\
g_h=\gcd(X_h,Y_h),\qquad a_h=X_h/g_h,\qquad
c_h=g_h/\gcd(g_h,Y_h/g_h),\qquad F_h=Y_h/\gcd(X_h^2,Y_h),\\
g=g_k,\qquad T=2\Delta/(g_{-1}g_0g_1),\qquad c_*=c_i c_j,\qquad Z=F_iF_j,\\
n=X_k,\qquad m=Y_k,\qquad S=i+j-2k=\pm3 .
\end{gathered}
$$
Call a prime external if it divides none of the six entries. For an integer $t\notin\{0,1,-1\}$ form
$$
D_t=2a_i a_j+tTg,\qquad
E_t=\prod_{\substack{p\mid D_t\\p\nmid 6Tgc_*t(t^2-1)}}p .
$$
For convenience take $E_t=1$ if $D_t=0$. Every prime counted in $E_t$ is external. For the natural choice $t=S$ one has
$$
D_S=\frac{2(n^2+Sm+2)}{g_i g_j},\qquad E_S=\prod_{\substack{p\mid D_S\\p\nmid6Tgc_*}}p .
$$
Indeed $X_iX_j=n^2+Sn+2$ and $Tg=2\Delta/(g_i g_j)$. Here $D_S$ is positive for $S>0$. For $S<0$ we have $n=N+1\ge4$, and $D_S$ cannot vanish since $n^2+Sm+2=0$ would force every prime of $m$ to divide 2, hence $n,m$ would be powers of two by matching, impossible modulo 4 for $n\ge3$.

**Individual bound.** Uniformly along any sequence with $\log|t|=o(H)$,
$$
\boxed{\log(Z E_t/T)\ge(153/416-o(1))H .} \tag{1}
$$
At the limit $\log Z/H\to11/112$ this strengthens to
$$
\boxed{\log E_t\ge(Q_0-o(1))H,\qquad Q_0=\frac{467}{1568}.} \tag{2}
$$
In particular this applies simultaneously to every fixed finite list of shifts. For $t=S$ the factor $Tc_* D_S$ is the third grouping of the four-term identity in [PR 103, §2](../gap-four/README.md), where the other two groupings are treated. Here there is no need to subtract a possible contribution from exactly doubled primes of the original entries.

**Many disjoint sets.** Still assuming $\log Z/H\to11/112$, fix $0<c<Q_0/2$, let $L=\lfloor\exp(cH)\rfloor$, and for $2\le t\le L$ let $E'_t$ retain only primes $p>L+1$ of $E_t$. All the $E'_t$ are pairwise coprime and
$$
\boxed{\sum_{t=2}^L\log E'_t\ge (Q_0-2c-o(1))LH.} \tag{3}
$$
For example with $c=Q_0/4$ at least $(1/2-o(1))L$ of the shifts satisfy $\log E'_t\ge Q_0 H/4$. Thus at least that many different external primes larger than $\exp(Q_0 H/4)$ are forced across this family.

These are restrictions on auxiliary integers. They do not give an upper bound on the external primes or contradict existence of the original configuration.

## 2. An identity and the external primes

Use the convention of PR 103
$$
B=4Z,\qquad R=\Delta^2/(Y_iY_j),\qquad W=BR=T^2g^2c_*,\qquad 0<W<B.
$$
Here $Z$ is the reduced denominator of $R$ since $Y_i,Y_j$ are coprime and $\gcd(\Delta^2,Y_h)=\gcd(X_h^2,Y_h)$. In particular $W/4$ is integral and coprime to $Z$. The identities recalled in [the return argument, §§2 and 5](../gap-return/README.md) give
$$
\begin{aligned}
J_t:=gTc_*D_t&=(B-W)m-(B+W)n+(t-S)W\\
&=(B+W)\Delta-2Wm+(t-S)W. \tag{4}
\end{aligned}
$$
For instance, expanding $X_iX_j=Y_iY_j-(2m+S)\Delta+\Delta^2$ yields (4) directly.

A prime $p\mid E_t$ cannot divide $m$ by matching and $p\nmid g$. If it divides $Y_h$, $h=i,j$, put $a=h-k$ and $b=h'-k$ for the other shift $h'$. Then $m\equiv n\equiv-a\pmod p$, and (4) gives $J_t\equiv(t+a-b)W\not\equiv0\pmod p$, since $a-b=\pm1$ and $p\nmid Tgc_*(t^2-1)$. This proves externality. It also excludes all primes of $Z$. When $t=S$, a prime $p\mid E_S$ cannot divide $B+W$ or $B-W$ either, by (4) and $p\nmid mnW$.

## 3. Multiplicities in the new slot

For (1) we may assume $\log Z=O(H)$, since $T^2<4Z$. For now allow $\log|t|=O(H)$. Then $T,g,c_*,B,W$ all have log $O(H)$. Write
$$
U=ZX_i^2/Y_i=F_j c_i a_i^2,\qquad V=ZX_j^2/Y_j=F_i c_j a_j^2.
$$
These are coprime positive integers. Each of $U,V,n,m$ has log $x+O(H)$ and log radical $O(H)$, by the return argument. Also $UV=Z c_* (a_i a_j)^2$. Thus $D_t>0$ eventually with $\log D_t=x+O(H)$, even for negative $t$ in this range.

Define
$$
f_w(u)=\frac{\log y}{y}\#\{p:\nu_p(w)>x^u\},\qquad
s_w=\lim\max\left(0,\max_{p\mid w}\frac{\log(\nu_p(w)/p)}{y}\right),\qquad
s=\max(s_n,s_m)
$$
after passage to subsequences. Put $P=\lim\log g/H$. For $U,V$ the return argument, (5), (7) and (9), gives
$$
\liminf(f_U+f_V)\ge1-u,\qquad
\liminf f_U,\liminf f_V\ge(s-u)_+,\qquad
P\ge(1-s)^2/2 . \tag{5}
$$
Suppose $\log\operatorname{rad}(D_t)=O(H)$. We claim for $0<u<1$ that
$$
\liminf(f_{D_t}+f_U),\ \liminf(f_{D_t}+f_V)\ge1-u,\qquad
\liminf f_{D_t}\ge(s-u)_+ . \tag{6}
$$
We will omit at most four shifts $t$ per configuration, identified below. No omission is needed for $\log|t|=o(H)$.

For the real estimates $V-U=Z(1-R)$, so $D_t/U$ and $D_t/V$ both approach $2/\sqrt{Z c_*}$ with relative error at most $\exp(-x+O(H))$. Indeed $2a_i a_j=2\sqrt{UV/(Zc_*)}$. The target has height $O(H)$ and is irrational, since $Z c_*$ has the same square class as $Y_iY_j$ by $c_hY_h=F_hg_h^2$. The [real threshold argument, §3](../gap-height/README.md) proves the two pair estimates.

For the local estimate take $s>0$ and choose a maximizing prime $p$ in $m$ or $n$, with valuation $e=p x^{s+o(1)}$, so $\log p=O(y)$. Set $z=J_t-(t-S)W$. By (4) and $B\Delta^2=W(m^2+Sm+2)$ we have
$$
\begin{array}{ll}
Bz^2-2W(B+W)^2\equiv0\pmod{p^e}&\text{if }p^e\mid m,\\
z^2-SWz-2W(B-W)\equiv0\pmod{p^e}&\text{if }p^e\mid n .
\end{array} \tag{7}
$$
Indeed in the second case $z\equiv(B-W)m$ and $(B-W)m^2-SWm-2W\equiv0$. Substitute $z=gTc_* D_t-(t-S)W$. Both resulting quadratics in $D_t$ have nonzero discriminant and coefficients of log size $O(H)$. Their constant terms are nonzero except possibly at
$$
(t-S)^2 W B=2(B+W)^2,\qquad
(t^2-St+2)W=2B, \tag{8}
$$
respectively. This excludes at most four shifts. The first would imply $Z\mid2$ by coprimality of $Z,W/4$. The second would imply $Z\mid(t^2-St+2)$, where the parenthesis is nonzero for admissible $t$ except possibly $t=\pm2$ of the same sign as $S$, in which case the equality itself is impossible. By [the earlier published-input bound](../gap-height/README.md), $\log Z\ge(11/112-o(1))H$, so neither occurs when $\log|t|=o(H)$.

For each applicable quadratic, some root $\alpha$ has $\nu_p(D_t-\alpha)\ge e/2-O(H)$. This root lies in $\mathbb Q_p$, for otherwise its conjugate would satisfy the same estimate, contradicting the nonzero discriminant of log size $O(H)$. Its absolute logarithmic height is $O(H)$ and it is nonzero. Thus $\nu_p(1-D_t/\alpha)\ge e/2-O(H)$. Apply [the degree-one local threshold argument, §§2–3](../gap-return/README.md) to obtain the final estimate in (6). In particular no restriction on the splitting of $p$ is assumed.

## 4. The primitive triple and the constants

Rearrange $2a_i a_j+tTg=D_t$ into a sum of two positive integers equal to a third, and divide by the common gcd. Its radical $\mathcal R_t$ satisfies
$$
\mathcal R_t\le 6 T g c_* |t|\, |t^2-1|\, E_t
$$
since $\operatorname{rad}(a_i a_j)\mid c_*$. To prove (1) or (2) assume $\log E_t=O(H)$, so (6) applies. For (3) we will instead keep the small-prime contribution explicitly.

The three lists of high valuations from $U,V,D_t$ survive in this primitive triple. More precisely, for fixed $\eta>0$ and $0<u<1-\eta$ count at $u+\eta$. A prime counted in $U$ or $V$ reaches $a_i$ or $a_j$ with at least half the exponent minus $O(H)$. The three lists are disjoint, since $U,V$ are coprime and a prime of high valuation in both $2a_i a_j$ and $D_t$ would yield the same in $tTg$ of log size $O(H)$. Dividing by the common gcd costs only $O(H)$ in each exponent. These exponents remain above $x^u$ uniformly.

By (5)–(6) their combined normalized lower count at argument $v\in(0,1)$ is at least $\tfrac32\max(1-v,2s-2v)$, by adding the three pairwise bounds and also the three individual ones. Integrate first with the shift $\eta$, apply Fatou and send $\eta$ to zero. Each exponent $e'$ contributes at most $\log(e')/H$ to the integral. The [published $8/3$ product bound](https://arxiv.org/pdf/2312.03566#page=4) on the primitive triple gives
$$
\liminf\frac{\log\mathcal R_t}{H}
\ge \frac9{32}\left(1+(2s-1)_+^2\right). \tag{9}
$$
Indeed the integral of $\max(1-v,2s-2v)$ is $(1+(2s-1)_+^2)/2$. For $\log|t|=o(H)$ we have $\mathcal R_t\ll Z E_t\exp(o(H))/(Tg)$ by $T^2g^2 c_*<4Z$. Therefore
$$
\liminf \frac{\log(Z E_t/T)}{H}\ge
\Phi(s):=\frac{(1-s)^2}2+\frac9{32}\left(1+(2s-1)_+^2\right).
$$
The minimum occurs at $s=17/26$ and equals $153/416$. At $\log Z/H\to11/112$, [the return argument, §6](../gap-return/README.md) forces $s=11/14$, so $\Phi(s)=621/1568$. Subtracting $11/112=154/1568$ gives (2).

## 5. Disjoint sets over exponentially many shifts

For $2\le t\le L$ let $P_t$ be the product of primes $p\le L+1$ dividing $D_t$ with $p\nmid6Tgc_*$. Every prime of $D_t$ outside $6Tgc_*$ larger than $L+1$ belongs to $E'_t$ since it avoids $t(t^2-1)$. Such a prime can occur at only one shift by $D_t-D_u=(t-u)Tg$. For shifts outside (8) we have uniformly
$$
\log P_t+\log E'_t \ge (Q_0-c-o(1))H. \tag{10}
$$
Indeed $\mathcal R_t\le6Tgc_*\,t P_t E'_t$. A subsequence violating (10) would have $\log\operatorname{rad}(D_t)=O(H)$ along the chosen shifts, allowing (5)–(9). The same subtraction as for (2) gives (10) since $\log t\le cH$.

Each prime in $P_t$ divides $D_t$ on just one residue class modulo $p$. With $J=L+1$,
$$
\sum_{t=2}^L\log P_t\le
\sum_{p\le J}\left(\frac Jp+1\right)\log p
\le J\log J+O(J).
$$
For the last estimate use $\sum_{p\le J}\lfloor J/p\rfloor\log p\le\log(J!)$ and $\sum_{p\le J}\log p=O(J)$, which follows by summing $\prod_{j<p\le2j}p\mid\binom{2j}{j}$ on dyadic intervals. Summing (10) now proves (3). For $c=Q_0/4$, any nonexceptional shift with $\log E'_t<Q_0 H/4$ has $\log P_t\ge (Q_0/2-o(1))H$. The same mean bound shows there are at most $(1/2+o(1))L$ such shifts. This proves the claimed proportion.

## 6. Full prime powers at the limiting coefficient

Continue at $\log Z/H\to11/112$, with $s=11/14$. Fix $0<\alpha<3/14$ and now use $L=\lfloor x^\alpha\rfloor$. For $2\le t\le L$ let $E'_t$ again retain the primes larger than $L+1$. For all but $o(L)$ shifts simultaneously,
$$
\boxed{\log E'_t\ge (Q_0-o(1))H,\qquad
\sum_{p\mid E'_t}\nu_p(D_t)\log p=(1+o(1))x.} \tag{11}
$$
The prime sets remain pairwise disjoint.

At the stated limit, [PR 104, §§2–4](../gap-product/README.md) with $b=3/8$ gives
$$
f_U(u)+f_V(u)\longrightarrow G(u)=\max(1-u,2s-2u)
$$
at $0<u<1$. Indeed the lower limit in (5) and saturation of the product estimate on $U+(V-U)=V$ give convergence of the integrals to $\int_0^1G$. Dominated convergence for the negative part of $f_U+f_V-G$ gives convergence in $L^1$ and monotonicity gives pointwise convergence.

For all these shifts we claim
$$
\nu_p(D_t)\le p x^{s+o(1)} \tag{12}
$$
uniformly, with no bound on $\operatorname{rad}(D_t)$. In fact put $Q=V-U$. We have
$$
4UV-t^2 ZW=Z c_* D_t(D_t-2tTg).
$$
A prime $p$ with $e=\nu_p(D_t)\ge p x^{s+\epsilon}$ for fixed small $\epsilon>0$ would make both $4U^2+4QU-t^2 ZW$ and $4V^2-4QV-t^2 ZW$ divisible by $p^e$. Their constant terms are nonzero and their discriminants $16(Q^2+t^2 ZW)$ are positive. As in §3 each target has a root in $\mathbb Q_p$ of height $O(H)$ giving relative accuracy of valuation at least $e/2-O(H)$. Thus both $f_U,f_V$ would have lower limit at least $s+\epsilon-u$ along that subsequence for small positive $u$, contradicting their sum. This proves (12).

The first part of (11) follows from (2) and the small-prime estimate of §5, now with $\log L=O(y)=o(H)$. For the second part we may neglect 2 by (12). No odd prime of $Tg$ divides $D_t$. Indeed any such prime would divide $a_i a_j$, hence have $\nu_p(X_h)>\nu_p(Y_h)$ at some $h=i,j$, forcing $\nu_p(\Delta)=\nu_p(g_h)$ and $p\nmid Tg$. Thus for every odd $p\le L+1$ dividing some $D_t$, the shifts form just one residue class modulo $p$. By (12) the mean contribution of these primes to $\log D_t$ is at most
$$
\frac{x^{s+o(1)}}{L-1}\sum_{p\le L+1}p\log p\left(1+\frac Lp\right)
\ll x^{s+o(1)}L=o(x).
$$
By the same difference identity, each prime $p>L+1$ of $c_*$ occurs for at most one shift, accounting for $O(H)=o(L)$ exceptional shifts. All other primes $p>L+1$ in $D_t$ belong to $E'_t$. Since $\log D_t=x+O(H)$, Markov's inequality gives (11).

## 7. Reproduction

Run `python3 gap-one/check_external.py | diff -u gap-one/check_external.log -` from the repository root. The script tests the rational constants and the identities on auxiliary inputs where every lower prime reappears at its upper shift. These inputs admit extra upper primes, so the support check concerns the matched prime divisors. The tests do not certify any global match or analytic estimate.
