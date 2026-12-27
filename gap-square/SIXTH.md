# Sixth powers at the same cutoff as squares

With the notation and hypotheses of [the main note](README.md), suppose $a=A^3,b=B^3$ so $n=gA^6,m=gB^6$. We prove $T\ge12$ at $Z\le M^{1/100}$. We count **all** rises. The smaller range $Z\le M^{1/300}$ in [PR 113](https://github.com/mateocebrian2-afk/erdos-850-research/blob/230d104e7456a28f8bb4eedea94dbde2bc53941d/gap-extremes/README.md) additionally gives the narrower multiplicity window for all the factors.

Section 4 of the main note already gives, for each sign at each $h=i,j$, a rise outside $B^2-A^2$. It remains to produce one rise **inside** the linear factor of each sign at both shifts.

## 1. Degree five and order eleven

Take $C=B\pm A$ and put $G_h=\gcd(g_h,C)$. For the other shift $h'$ set
$$
s_i=-t_i,\quad s_j=t_j,\quad D=s_hF_{h'},\quad
u=\frac{d c_{h'}g_h}{Dg_{h'}},\quad c=-2Z/W,\quad
w=C/B,\quad v=1-(1-w)^6=\Delta/m .
$$
As in PR 113, (2), we have $u=v(1+c u^2)$ and $|u|<2$. These follow from $m=t_jY_i-t_iY_j$ and $t_it_j=2$.

In the indeterminates $w,c$ take
$$
f=v+cv^3+2c^2v^5+5c^3v^7+14c^4v^9.
$$
Form the five-by-six matrix with entries $[w^{j-i}]f$ in rows $6\le j\le10$ and columns $0\le i\le5$. Use the signed maximal minors as coefficients of $Q$ in increasing powers of $w$, removing their common polynomial content. Let $P$ be $Qf$ through degree five. The exact [certificate](sixth.py) verifies the following statements.

* $P,Q\in\mathbb Z[w,c]$ have degrees at most 5 and 12 in the respective variables, $w^{11}\mid Qf-P$, and both sums $\sum |[w^i c^j]P|\,2^{i+j}$ and its counterpart for $Q$ are less than $2^{96}$.
* $R=(PQ-v(Q^2+cP^2))/w^{11}$ is a polynomial of degree at most five in $w$. The polynomial $(1+t)^5 R(2t/(1+t),-2-z)$ has 153 nonzero coefficients, all positive, including its constant term.

At our point $0<w<2,c<-2$. Therefore $uQ-P\ne0$, since its vanishing would force $R=0$ by the equation for $u$.

## 2. A nonzero multiple of the eleventh power

Direct substitution of $u-v=cvu^2$ gives
$$
u-f=c^5v^5u^2(u^4+4u^3v+9u^2v^2+14uv^3+14v^4).
$$
Hence $G_h^{11}$ divides the nonzero integer
$$
J=W^{17}D^6g_{h'}B^5(uQ-P).
$$
Indeed $B$ and $g_{h'}$ are units at primes of $G_h$. The terms of $Qf-P$ contain at least eleven factors $w$. In $Q(u-f)$ the displayed identity supplies eleven factors of $v,u$ together. Each of $w,v,Du$ is locally divisible by $G_h$. The powers of $D,W$ clear the denominators of the at most six factors of $u$ and seventeen factors of $c$. Global integrality follows from the original form of $J$.

By $|D|\le2Z$, $g_{h'}\le\sqrt{2MZ}$, $B^6<M$ and $W^{12}|P|,W^{12}|Q|<2^{96}Z^{12}$,
$$
G_h^{11}\le |J|<2^{105} Z^{47/2}M^{4/3},\qquad G_h<M^{4079/26400}. \tag{1}
$$
The second bound uses $M>2^{800}$.

## 3. A linear factor at each shift

We have $G_i G_j\ge C/d$ by coprimality. Also
$$
\frac Cd\ge\frac{\Delta}{6d g B^5}
=\frac{\sqrt{Y_iY_j}\sqrt{c_i c_j}}{6\sqrt Z\,g^{1/6}m^{5/6}}
\ge\frac{M^{1/6}\sqrt{c_i c_j}}{8 Z^{7/12}}.
$$
Use $g\le2\sqrt Z$ and $(M-1)/(M+1)>15/16$. At $h'$, nonrises cost at most $c_{h'}$. Discarding 2 if it also changes at $k$, or if assigned to the other sign, costs at most 2 in $G_{h'}$. Indeed in the first situation a rise has lower valuation one, and in the second $\nu_2(C)\le1$ because cubing preserves the two valuations of $B\pm A$ when both are odd.

Thus the lower product of retained rises at $h'$ dividing the assigned linear factor is at least
$$
\frac{G_{h'}}{2c_{h'}}\ge
\frac{M^{1/6}}{16Z^{7/12}G_h}\sqrt{\frac{c_h}{c_{h'}}}
>\frac{15}{16}M^{7/5280}>1.
$$
For the strict bound use $\sqrt{c_h/c_{h'}}>d c_h/\sqrt Z$, $d c_h\ge15$ and (1). This supplies two disjoint rises per sign at both shifts, one inside the linear factor and one outside $B^2-A^2$. Adding the four separate witnesses in §2 of the main note gives twelve.
