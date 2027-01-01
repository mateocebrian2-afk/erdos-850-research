# What the three width bounds can rule out

These are two negative controls for the [Stage 102 bounds](../stage102/Widths102.md). Neither is a match for Erdős #850. They isolate which assumptions must still be used. The first uses genuine prime valuations but only one inclusion. The second keeps both support inclusions in an abstract model that allows nonintegral factors.

Use $X_i=x+i$, $Y_i=y+i$, $\Delta=y-x$, $g_i=\gcd(X_i,Y_i)$, $d_i=X_i/g_i$, $n_i=Y_i/g_i$, and $M_0=M_2=g_1$, $M_1=\operatorname{lcm}(g_0,g_2)$. The weights are $w(p)=1+\lfloor k\log_2 p\rfloor$ and $L_i=1+\lfloor k\log_2 M_i\rfloor$, for integers $k\ge1$.

## 1. Exact integer triples, only forward inclusion

For any integers $A\ge3$, $B\ge6$ and real $\eta>0$, there are arbitrarily large **odd** $x<y$ with $y<x^{2+\eta}$ for which the following properties hold.

* At each position the lower prime support is a strict subset of the upper one. A prime of lower valuation at least $A$ drops to 1, and another multiplies its valuation by at least $B$.
* The six entries are multiplicatively independent and $8\mid\Delta$.
* All three width bounds hold at **every** precision, using the upper support as in [rowWidth99](../stage99/Window99.lean).

Choose six distinct odd primes $p_i,q_i$ and an odd integer $m>A$ with $1/m<\eta$ and $\gcd(m,q_0q_2)=1$. Set $x=n^m-1$. Choose $n$ by the Chinese remainder theorem with
$$
 n\equiv 2\pmod4,\qquad
 n\equiv 1,0,-1 \pmod{p_0^A,p_1,p_2^A}
$$
where the last three congruences are paired in order. Likewise impose $n\equiv 1+q_0,q_1,-1+q_2$ modulo $q_0^2,q_1^2,q_2^2$, respectively. Then $\nu_{p_i}(X_i)\ge A$ and $(\nu_{q_i}(X_i))_{i=0}^2=(1,m,1)$ by binomial expansion. Choose three more distinct odd primes $r_i$ outside these six and not dividing $2^m(2^{2m}-1)$. Require $n\equiv2\bmod r_i$ for each. None divides any $X_j$.

Write $R_-=\operatorname{rad}(X_0X_1X_2)$ and $\Delta=hR_-$. Choose $h$ as a positive representative satisfying
$$
 h\equiv0\pmod4,\qquad h\equiv1\pmod{p_i},\qquad
 h\equiv-X_i R_-^{-1}\pmod{r_i},
$$
$$
 h\equiv-\frac{X_i}{q_i}\left(\frac{R_-}{q_i}\right)^{-1}
 \pmod{q_i^{B\nu_{q_i}(X_i)-1}}.
$$
All the inverses exist. The moduli are pairwise coprime and independent of $n$, so $h$ is bounded independently of $n$. As $R_-\le n(n^{2m}-1)$, the height claim follows for large $n$. These congruences give the stated changes and $r_i\mid Y_i$. Each $r_i$ occurs in just one upper entry and no lower entry. Any multiplicative relation thus has all upper coefficients zero. The lower entries are pairwise coprime and exceed 1, which proves independence.

The gcd definitions imply $X_i\equiv Y_i$ and $X_i^2\equiv1\bmod M_i$ with residue 1 on the right. The upper support contains both supports in each position. Hence [spreadFour102](../stage102/Spread102.lean) and [spreadTwo102](../stage102/Right102.lean) apply. The actual upper radical cannot divide $\Delta$, since each $r_i$ misses $\Delta$.

A separate integer example is $x=100165623$, $y=2247469982540063834910964983$. Run `python3 stage103/relax103.py` to check the full prime factorizations by trial division, both extreme changes in each position and the width bounds at four precisions. This example uses the same inclusion and independence argument.

## 2. A finite list of gcd tests with formal factors

Fix an arbitrary integer $J\ge5$. Keep the entries, the gap, the gcds and the reduced fractions as genuine integers. Only for recording multiplicities, allow distinct **real** bases larger than 2 in addition to the base 2. A support here is the set of labels in a specified product, and a formal gcd takes the minimum exponent at each label. There is no claim of unique factorization over real bases.

Choose six distinct primes $P_i,Q_i>100$. Set $\Delta=8\prod_i P_iQ_i$ and impose
$$
 x\equiv1\pmod4,\qquad X_i\equiv0\pmod{P_i^{J+1}},\qquad
 Y_i\equiv0\pmod{Q_i^{J+1}}.
$$
One may additionally require a fresh prime outside $\Delta$ in each of the six entries by six further congruences at distinct primes. The Chinese remainder theorem gives arbitrarily large $x$. Then
$$
 g_i=\epsilon_iP_iQ_i,\qquad (\epsilon_0,\epsilon_1,\epsilon_2)=(1,2,1),
 \qquad P_i^J\mid d_i,\qquad Q_i^J\mid n_i .
$$
Each $P_i$ has actual valuations at least $J+1$ and exactly 1 in the two entries. The roles reverse for $Q_i$. These primes, which occur in no other position, already imply rank six.

Split $P_i=u_i v_i$, $Q_i=w_i z_i$ into real factors. For $D_i=d_i/P_i^J$ and $E_i=n_i/Q_i^J$ take
$$
 a_i=\lfloor\log_{b_i}D_i\rfloor,\quad u_i=D_i^{1/a_i},\qquad
 c_i=\lfloor\log_{e_i}E_i\rfloor,\quad w_i=E_i^{1/c_i},
$$
using the six integers from 3 to 8 once each for $b_i,e_i$. As $x$ grows the four types of labels approach $b_i,P_i/b_i,e_i,Q_i/e_i$, all distinct and larger than 2. Thus for sufficiently large $x$ all twelve real factors are distinct, and the exponents are positive integers. We obtain the exact factorizations
$$
 d_i=u_i^{J+a_i}v_i^J,\qquad n_i=w_i^{J+c_i}z_i^J,\qquad
 g_i=\epsilon_i u_i v_i w_i z_i .
$$
Consequently $X_i,Y_i$ have identical formal supports, formal gcd $g_i$, and formal radical product $\prod g_i=\Delta/4$. For each $1\le h\le J$ both the actual and formal gcds satisfy
$$
 \gcd(d_i,\Delta^h)=P_i^h,\qquad \gcd(n_i,\Delta^h)=Q_i^h.
$$
Indeed $d_i,n_i$ are odd and have no other prime of $\Delta$ in their ordinary support. These identities also hold after taking the products over the three positions. Thus the truncated terms $R_{h+1},S_{h+1}$ from [Stage 95](../stage95/README_ETAPA95.md) agree in the integer and formal calculations through this range.

In each position denote the weighted lower and upper masses by $F,H$. The label $w_i$ has exponents $1,1+J+c_i$. In $F(1+J+c_i)-H$ all label contributions are nonnegative, and the contribution from $u_i$ is at least $w(u_i)a_i c_i$. Therefore
$$
 W_i\ge w(w_i)w(u_i)a_i c_i\ge k^2a_i c_i,
 \qquad L_i\le k(1+\log_2\Delta).
$$
All three bounds hold with arbitrarily large slack uniformly in $k$. The model retains the numerical width inequalities, the common difference, and any prescribed finite depth of the displayed gcd tests. It discards the arithmetic of the labels as actual primes. The fresh primes outside $\Delta$ make both genuine support inclusions fail. An argument using the full prime-divisibility conditions can distinguish this model immediately.
