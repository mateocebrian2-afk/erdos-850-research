# Erdős #850 | Opposite signs force simultaneous rises in multiplicity

27 December 2026 · Proposed partial results for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed the arguments and implemented the checks. Independent mathematical review is pending.

## 1. An explicit obstruction and a sharp exponent for the split

Let $M>N\ge3$ be integer centers with $X_h=N+h$ and $Y_h=M+h$ having the same prime divisors for $h=-1,0,1$. Choose consecutive shifts $i<j$ and let $k$ be the remaining endpoint. Define
$$
\Delta=M-N,\quad g_h=\gcd(X_h,Y_h),\quad F_h=Y_h/\gcd(Y_h,X_h^2),
\quad c_h=g_h/\gcd(g_h,Y_h/g_h),\quad Z=F_iF_j .
$$
Suppose $Y_l/X_l$ is a rational square at **any** one shift $l$. Thus $X_l=g_l a^2$, $Y_l=g_l b^2$ for coprime integers $1\le a<b$. For $h\in\{i,j\}$ with $h\ne l$, write
$$
B_{h,\pm}=\gcd(g_h,b\pm a).
$$
Assign each prime of $g_h$ to the sign of larger valuation in $b+a,b-a$, breaking ties toward $+$. Write $r=\nu_p(X_h)$ and $w=\nu_p(Y_h)$. For $0<\eta\le1$ let
$$
L_{h,\pm}(\eta)=
\prod_{\substack{p\mid g_h\text{ assigned to }\pm\\ |w-2r|<\eta r}}p^r .
$$

**Theorem A.** With no height cutoff and no Pell index restriction,
$$
\boxed{Z\le M^{1/100}
\quad\Longrightarrow\quad L_{h,+}(1/2),\ L_{h,-}(1/2)>M^{1/32}.}
$$
In each indicated shift there must be **two distinct rising primes**, one for each sign, with $3r/2<w<5r/2$, and a third prime with $w<r$. When the square ratio occurs at $k$, this applies at **both** $i$ and $j$. For all sufficiently large $M$, even $Z\le M^{1/50}$ forces these three changes at every indicated shift.

**Distinct primes.** With $Z\le M^{1/100}$, even without the square hypothesis, one can choose all the witnesses below to be distinct primes, including across the endpoints. The row with the most specific applicable hypothesis gives the corresponding count.

| Location of a square ratio | Rises with $3r/2<w<5r/2$ at $i,j$ | Falls with $r>40w$ at $i,j$ | At $k$ | Total at least |
|---|---|---|---|---:|
| No assumption | One per shift | One per shift | $w>100r$ and $r>100w$ | 6 |
| At $i$ or $j$ | One there, two at the other shift | One per shift | Same | 7 |
| At $k$ | Two per shift | One per shift | Same | **8** |

The two rises at a shift can be chosen from opposite signs. The proof in §6 treats the only possible duplicated prime, 2.

**Theorem B.** Along any such sequence with $M\to\infty$ and $\log Z=o(\log M)$, at each indicated shift and for every fixed $\eta$ as above,
$$
\boxed{B_{h,\pm}=M^{1/4+o(1)},\qquad
L_{h,\pm}(\eta)=M^{1/4+o(1)},\qquad
\prod_{\substack{p\text{ in }L_{h,\pm}(\eta)}}p^w=M^{1/2+o(1)}.}
$$
In particular no one upper prime power at that shift can exceed $M^{1/2+o(1)}$. When $l=k$, this improves the earlier lower exponent $1/8$ for each of the four divisors in [PR 111, §3](https://github.com/mateocebrian2-afk/erdos-850-research/blob/fd46b81775dd3b2db74d10db22ee96325576c286/gap-split/MIXED.md). When $l=i$ or $j$ the earlier divisor sizes suffice, and we give the explicit bounds and multiplicity consequences.

The proofs below are elementary. [Fixed higher powers](POWERS.md) extends the split to every fixed degree, including higher powers at the omitted position. [Near exact doubling](COUNTS.md) uses additional analytic input to study the integer discrepancies $-1,0,1$ separately from the relative window above. Neither balanced rises nor triples with no square ratio have been ruled out in general.

## 2. Basic identities

Put $g=g_k$, $n=X_k$, $m=Y_k$, $t_h=h-k$ for $h=i,j$, and $d=\Delta/(g_i g_j)$. The adjacent gcds are coprime divisors of $\Delta$, so $d$ is integral. Since $\gcd(g,g_i g_j)\le2$, we have $g\mid 2d$. Direct cancellation gives
$$
c_hY_h=F_hg_h^2,\qquad
R=\frac{\Delta^2}{Y_iY_j}=\frac{d^2c_ic_j}{Z}\in(0,1).
$$
Indeed $Y_i,Y_j>\Delta$. Consequently $d\le\sqrt Z$, $g\le2\sqrt Z$, $c_ic_j\le Z$, and
$$
\frac{M-1}{\sqrt Z}\le\Delta,\qquad
\frac{M}{4Z}\le X_h,\qquad
\sqrt{(M-1)/Z}\le g_h\le\sqrt{2MZ}\quad(h=i,j).
$$
For the second inequality, $1/Z\le1-R\le 2(N+1)/(M+1)$ and $N-1\ge(N+1)/2$. In particular $|\log(g_i/g_j)|\le\log(2Z)$.

## 3. Comparing the two positions for one sign when $l=k$

Choose either $u=b+a$ or $u=b-a$, and let $v$ be the other one. Set $X=g_i/u,\ Y=g_j/u$. Since $g u v=d g_i g_j$ and $2b=u+v$, the identity $t_jY_i-t_iY_j=m=g b^2$ gives the exact equation
$$
c_i c_j(dXY+g)^2
-4g(t_j F_i c_j X^2-t_i F_j c_i Y^2)=0. \tag{1}
$$
It is quadratic in each variable. Its five coefficients have absolute values at most $16 Z^2$ by §2. Homogenize separately in each argument. No fixed rational projective value of one argument makes the equation identically zero in the other. The mixed coefficient handles finite nonzero values, while the constant and $X^2Y^2$ terms handle zero and infinity.

For a rational projective point $z=[s:t]$ in coprime integers write $h(z)=\log\max(|s|,|t|)$. Fixing one coordinate $z$ leaves a nonzero binary quadratic with integer coefficients of absolute value at most $32Z^2\exp(2h(z))$. If one root is rational the other is rational as well, allowing infinity and repeated roots. Their heights satisfy
$$
h(z')+h(z'')\le 2h(z)+K,\qquad K=\log(64Z^2). \tag{2}
$$
Indeed by Gauss's lemma the form is a nonzero integer times two primitive linear factors. For $(a_1 U+b_1 V)(a_2 U+b_2 V)$ the largest coefficient is at least half the product of the two maximum norms. If the maxima multiply in a corner term this is immediate. Otherwise suppose they yield $|a_1 b_2|$. If both corners have size less than half that value then $|b_1 a_2|<|a_1 b_2|/4$, so the middle term suffices.

Start from the coordinate of larger height and then the other. Repeatedly keep the latest coordinate fixed and replace the preceding one by the other root in its variable, alternating variables. The resulting heights $h_0,h_1,\ldots$ satisfy
$$
0\le h_s\le h_0-s(h_0-h_1)+K s(s-1)/2
$$
by summing the consecutive differences in (2). For $h_0>0$ take $s=\lceil\sqrt{2h_0/K}\rceil$, obtaining $h_0-h_1\le\sqrt{2h_0K}$. The case $h_0=0$ is immediate. Since $h_0\le\log(2M)$ and $h(g_h/u)=\log\max(g_h,u)-\log B_{h,\pm}$ for the selected sign, this proves
$$
\boxed{\left|\log\frac{B_{i,\pm}}{B_{j,\pm}}\right|
\le\sqrt{2\log(2M)\log(64Z^2)}+\log(2Z).} \tag{3}
$$

The product $B_{i,\pm}B_{j,\pm}=\gcd(g_i g_j,u)$ lies between $u/d$ and $u$ since $u\mid d g_i g_j$. Also
$$
2\sqrt{2M}\ge u\ge b-a=\frac{\Delta}{g(b+a)}
\ge \frac{\Delta}{2\sqrt{g m}}\ge \frac{\sqrt M}{8Z^{3/4}} .
$$
Writing $x=\log M$, (3) therefore gives
$$
\log B_{h,\pm}\ge\frac{x}{4}-\frac98\log Z-\log4
-\sqrt{\tfrac12\log(2M)\log(64Z^2)}. \tag{4}
$$
With $\log Z=o(x)$, the product estimate and (3) give both sides of the claimed asymptotic for each $B_{h,\pm}$.

## 4. Square ratio at one member of the pair

For $l=i$ or $j$ let $h$ denote the other member. Now $(b+a)(b-a)=d g_h$, so $B_{h,\pm}\ge(b\pm a)/d$. Since $g_l b=\sqrt{g_lY_l}\le(2M)^{3/4}Z^{1/4}$, we get
$$
B_{h,\pm}\ge\frac{\Delta}{2d\,g_l b}
\ge \frac{M^{1/4}}{8 Z^{5/4}}. \tag{5}
$$
Also $b^4=F_lY_l/c_l\le2MZ$, so $B_{h,\pm}\le2(2MZ)^{1/4}$.

## 5. Converting divisors to changes of multiplicity

For either location $l$, let $P_{h,\pm}$ be the product of $p^{\min(r,w)}$ over primes assigned to that sign, before restricting the exponents. We have
$$
 B_{h,\pm}/2\le P_{h,\pm}\le 4 B_{h,\pm}.
$$
Indeed $\gcd(b-a,b+a)\mid2$ and $g_h\mid g_l(b-a)(b+a)$ with $\gcd(g_h,g_l)\le2$. Thus every odd prime of $g_h$ goes fully into exactly one sign. At 2 the smaller valuation in the signs is at most one, and at most one additional unit of valuation can be supplied by $g_l$.

At any prime of $Y_h$,
$$
\nu_p(F_h)=(w-2r)_+,\qquad
\nu_p(c_h)=(2\min(r,w)-w)_+ .
$$
If $w\le r$, the entire exponent $\min(r,w)=w$ is paid by $c_h$. If $w>r$ but $|w-2r|\ge\eta r$, the exponent $r$ is at most $\nu_p(F_hc_h)/\eta$. Hence
$$
\log B_{h,\pm}-\log 2-\frac{2}{\eta}\log Z
\le \log L_{h,\pm}(\eta)\le\log B_{h,\pm}+\log4 . \tag{6}
$$
On the retained primes, the log of the upper product differs from twice $\log L_{h,\pm}(\eta)$ by at most $\log(F_h c_h)\le2\log Z$. On the omitted primes, the total log of the upper powers is $O_\eta(\log Z)$ by the same valuation formulas. This proves Theorem B.

For Theorem A use $\eta=1/2$. The small range is empty under its hypothesis. Indeed if $M<2^{256}$ and $Z\le M^{1/100}$, then the integer $Z$ is at most 5 since $6^{100}>2^{256}$. Now $2\le g\le 2\sqrt Z<5$, because $n\ge2$ and $n,m$ have exactly the prime divisors of $g$. Thus $n,m$ are powers of the same single prime and $n=g\le4$. Hence $N\le5$ and §2 gives $M\le4 Z X_i\le120$. But $Z\ge2$ by $0<d^2c_ic_j<Z$, contradicting $M\ge Z^{100}$.

When $M\ge2^{256}$ and $Z\le M^{1/100}$, (4) and (6) give
$$
\frac{\log L_{h,\pm}(1/2)}x
\ge \frac14-\frac{41}{800}-\frac3{256}
-\sqrt{\tfrac12(1+1/256)(6/256+2/100)}
>\frac1{32}.
$$
Equations (5) and (6) give at least $1/4-21/400-4/256>1/32$ in the other case. With $Z\le M^{1/50}$ and $M$ sufficiently large, the corresponding lower limits are at least $1/4-41/400-\sqrt{1/50}>0$ and $1/4-21/200>0$. Finally $X_h/g_h\ge\sqrt M/(4\sqrt2 Z^{3/2})>1$ in the two remaining ranges. A prime of this quotient is a falling prime and differs from the two rising ones.

## 6. Counting distinct primes at all three shifts

The small-range argument in §5 used no square assumption. Thus $Z\le M^{1/100}$ implies $M\ge2^{256}$ throughout this section. We use $2\le M^{1/256}$ and §2. For $h=i,j$ we have
$$
\frac{X_h}{g_h}\ge\frac{\sqrt M}{4\sqrt2 Z^{3/2}}>M^{19/40},\qquad
g_h\ge\sqrt{M/(2Z)},\qquad
g\le2\sqrt Z\le M^{1/256+1/200}.
$$

**Rises at the pair.** In the absence of a signed conclusion, use all primes of $g_h$ together. By the calculation in (6), the product of $p^r$ with $3r/2<w<5r/2$ is at least $g_h/(F_h c_h)^2\ge\sqrt{M/(2Z)}/Z^4>M^{1/32}$. Thus every required group, signed or unsplit, has lower product greater than $M^{1/32}$. If 2 lies in such a group and also changes multiplicity at $k$, then $h,k$ must be the two even endpoints. We have $w\ge2$ at $h$, so the upper exponent at $k$ is one. Since it changes, the lower exponent at $k$ exceeds one, whence $r=1$ at $h$. The prime 2 then contributes only 2 to the group's lower product and we can choose an odd rising prime instead.

**Large changes.** If $r\le40w$ at every falling prime of $h$, then $X_h/g_h\le c_h^{39}\le Z^{39}$, since the falling primes contribute $p^w$ to $c_h$. This contradicts the displayed lower bound. At $k$ we have
$$
n\ge M/(4Z),\qquad m\ge M/2,\qquad
g^{100}\le M^{100(1/256+1/200)}<\min(n,m).
$$
If no $w>100r$ occurred there we would have $m\le g^{100}$ by matching. Reversing the entries proves the other direction.

**The possible collision.** Consecutive shifts have disjoint supports. A prime shared by endpoints must be 2, and two falls at 2 are impossible since one of the lower even endpoints has valuation one. The only possible forced duplication remaining is between a fall $r>40w$ at the endpoint $h$ of the pair and a rise $w>100r$ at $k$. Suppose both choices are forced to use 2. The odd part of $X_h/g_h$ is at most $c_h^{39}$ and the odd part of $m$ is at most $g^{100}$. Therefore
$$
2^{\nu_2(X_h)}>M^{19/40-39/100}=M^{17/200},\qquad
2^{\nu_2(m)}\ge M/(2g^{100})>M^{17/200}.
$$
Put $B=2^{\min(\nu_2(X_h),\nu_2(m))}$ and $W=d^2c_ic_j$. Modulo $B$, we have $m\equiv0$, $n\equiv-t_h$, $\Delta\equiv t_h=\pm2$, and $Y_iY_j\equiv t_i t_j=2$. The exact identity $Z\Delta^2=WY_iY_j$ now gives
$$
 B\mid4Z-2W,\qquad 0<4Z-2W<4Z\le4M^{1/100}<M^{17/200}<B .
$$
This contradiction allows distinct choices and proves the table.

## 7. Reproduction

Run `python3 check.py` here with SymPy installed and compare with [check.log](check.log). The [checks](check.py) cover exact constants, the biquadratic identity, local valuations, 57 sample auxiliary polynomials and 2,520 synthetic tuples with a prescribed power ratio. The tuples need not have matching supports. The checks test parts of the arguments and do not certify the asymptotic deductions.
