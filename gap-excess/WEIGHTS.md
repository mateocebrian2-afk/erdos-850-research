# A restriction on powers and the sizes of the two rises

Use the table and hypotheses in [§1](README.md), at most nine primes in total, and sufficiently large heights. Assume the changing member $p$ of $S=\{2,3\}$ is the selected fall at $e$. In particular no secondary change at $e,f$ is possible. Any secondary change would be at $k$, since a switch involves 2, its selected occurrence would have to be at $e$, and $f$ is adjacent to $e$. Thus
$$
V=X_e^2/Y_e\text{ is an integral }S\text{-unit},\qquad
Z=\ell^d,\qquad [X_e]_{S^c}^2=Y_e/c_e ,
$$
where brackets retain the indicated prime factors with multiplicity. Indeed both rises at $e$ double exactly and every other prime there belongs to $S$ and is falling or unchanged.

## 1. Statement

Fix any positive integer $a$, odd if $\epsilon=e-f=-1$. If $V$ is an $a$-th power along an unbounded sequence, then
$$
\boxed{\alpha=\varphi(a)/a\ \ge\ 0.989975.} \tag{1}
$$
This excludes **every odd prime through 97**, and all even exponents when $\epsilon=1$. The assertion is for each fixed $a$. It gives no uniform exclusion of growing prime divisors. When $V=p^D$, taking $a=3$ rules out $3\mid D$ eventually. Also $D$ is odd for $\epsilon=1$. In the other orientation the order quotient in [§4](README.md) is already odd. Thus both retained primes at $f$ have order $D$ modulo signs and are $1\bmod 2D$.

Here is a quantitative form. Take limits along a subsequence, writing
$$
z=\lim\frac{\log Z}x,\quad s=\lim\frac{\log c_e}x,\quad
c=\lim\frac{\log c_f}x,\quad \eta=\lim\frac{\log(M/N)}x .
$$
We have $0\le\eta\le z\le .01$ and $0\le s+c\le z$. For the two retained rises at $f$ (excess first), then its selected fall, and finally the two selected primes at $k$, use labels $i=1,\ldots,5$. Let
$$
x_i=\lim r_i\log q_i/x,\qquad y_i=\lim w_i\log q_i/x,\qquad \Delta=x_1-x_2,\qquad G=x_4y_4+x_5y_5.
$$
Only in this note $\Delta$ is a difference of normalized logarithms. We will prove
$$
\boxed{\begin{aligned}
 (1-\alpha)+\alpha s+3c(z+c)+2\eta\big(\alpha(1-s)-2c\big)
 +4(\Delta+z/4)^2+2\alpha G
 \ \le\ z+z^2/4 .
\end{aligned}} \tag{2}
$$
The coefficient of $\eta$ is positive, as shown below. In particular with $a=1$, the two lower contributions differ by at most $\tfrac12\sqrt{z+z^2/4}+z/4\le .05257$. If $\log Z=o(x)$, each is $1/4$ in the limit, and the least odd prime divisor of the exponent gcd of $V$ escapes every fixed bound (assign infinity when there is none).

## 2. Interpolation with unequal weights

Write $V=L^a$, an integral $S$-unit power. Let $X=X_e$, $\tau=k-e$, $H=\sqrt{nm}\in\mathbb Z$. Use the formal relations
$$
Y_e=X^2/L^a,\qquad H^2=(X+\tau)(X^2/L^a+\tau).
$$
For positive integers $A,B$ take the $2aAB$ monomials
$$
L^i X^j H^b,\qquad 0\le i<aA,\quad 0\le j<B,\quad b=0,1. \tag{3}
$$
They are formally independent over the rationals. The variables $L,X$ are algebraically independent, and the radicand has a simple zero at $X=-\tau$ over $\mathbb Q(L)$.

For each label $h$ with $x_h y_h>0$, choose a fixed positive parameter $u_h$. Labels with zero product are omitted. At the position $t=f$ or $k$ of this label use variables $U=X_t$, $T=Y_t$ and $\lambda=e-t$. Thus
$$
L^a=(U+\lambda)^2/(T+\lambda),\qquad X=U+\lambda .
$$
The prime $q_h$ tends to infinity and $q_h\nmid a\lambda$ eventually. At the origin, $L$ has a branch with constant term $\rho$ satisfying $\rho^a=\lambda$. For $t=f$ its degree over the rationals is at most $\varphi(a)$. Indeed for $\epsilon=1$ the order divides $a$, and for $\epsilon=-1$ with $a$ odd the order is twice a divisor of $a$. For $t=k$ use the bound $a$.

At $f$, expand $H=\sqrt{(U+k-f)(T+k-f)}$ with either constant term $\pm(k-f)$. At $k$ keep the coefficients of $1,H$ separate with $H^2=UT$. The choice of factor for $\rho$ and of sign at $f$ can be fixed on a subsequence for every label. To see the local interpretation, lift the residue of $L$ to the unique $q_h$-adic root of $R^a=\lambda$ in that class. It determines an embedding of the corresponding root field into $\mathbb Q_{q_h}$. The formal branch is obtained recursively by division by the unit $a\rho^{a-1}$, and the square root at $f$ uses the unit $\pm2(k-f)$. The coefficients are integral at these places. The series converge at the given $U,T$ and recover the actual values by uniqueness in their residue classes.

In a linear combination of (3) impose vanishing of every coefficient of $U^jT^b$ for
$$
j x_h+b y_h<u_h B .
$$
At $k$ impose this on both parts separately. Express the conditions in a rational basis of the root field. With $d_h=\alpha$ at $f$ and $d_h=2$ at $k$, the total codimension is at most
$$
K=a\sum_h d_h\left(\frac{u_h^2B^2}{2x_h y_h}+O(B+1)\right). \tag{4}
$$
This counts lattice points in the right triangles by summing the row lengths. All conditions have fixed rational coefficients for fixed dimensions and choices, even though the primes vary.

Choose an integral basis over the rationals of the resulting space, of dimension $D_0\ge 2aAB-K$. Its evaluations are divisible by
$$
Q=\prod_h q_h^{m_h},\qquad
m_h=\min\{j r_h+b w_h\mid j,b\in\mathbb Z_{\ge0},\quad j x_h+b y_h\ge u_h B\}.
$$
In particular $\log Q\ge (1-o(1))Bx\sum_h u_h$ at fixed dimensions. This follows by comparing each of the two actual positive weights with its limit. There is no rounding loss at a large moving prime. At $k$ any extra valuation from the factor $H$ can only help.

## 3. Product estimate at the fixed places

Divide the vector of evaluations by $Q$, giving an integer vector of norm at most $\exp(O_{a,A,B}(x))$. At each of $\infty,2,3$ order (3) by decreasing local magnitude and row-reduce the chosen basis in that order. There are finitely many possible changes of basis. The resulting independent linear forms on the vector are bounded in magnitude by a fixed constant times the pivot magnitudes divided locally by $|Q|_v$.

Before removing nonpivots the log product over all three places, divided by $2aAB x$, is at most
$$
(B-1)(1-s)/4+1/2+o(1).
$$
Indeed $L$ contributes zero by the product formula, the outside part of $X$ has log $((1-s)/2+o(1))x$, and $H\le M+1$. There is no loss from removing columns at infinity. At 2 and 3 together removing at most $K$ columns per place costs at most
$$
K\big((1-2\eta+o(1))A+B+1+o(1)\big)x ,
$$
since $a\log L=\log V=(1-2\eta+o(1))x$ and $X,H\le M+1$. The common division saves $D_0\log Q$ because $Q$ is coprime to 6.

For each fixed dimension with $D_0\ge2$ an upper bound strictly negative on the scale $x$ is impossible on our subsequence. Indeed [the $p$-adic Subspace Theorem, Evertse 11.1.2](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf#page=2) would put these vectors in finitely many proper rational subspaces, by taking a sufficiently small fixed positive exponent. Zero vectors also yield a relation. A fixed nontrivial relation on the chosen basis gives a nonzero formal function by independence. The field of $L,X,H$ is finite over $\mathbb Q(n,m)$ since $X=n-\tau$, $L^a=X^2/(m-\tau)$ and $H^2=nm$. Taking the norm and clearing denominators yields a fixed nonzero polynomial relation in $n,m$, impossible by [PR 120 §3](../gap-classes/README.md). Equivalently multiply over all roots of the two defining powers, whose denominators are nonzero here.

Take the height limit first with the entire space fixed. Then use $A=B^2$ and let $B$ tend to infinity. In the bound divided by $2aAB^2 x$, (4) gives
$$
0\le \frac{1-s}{4}+(1-2\eta)\sum_h\frac{d_h u_h^2}{4 x_h y_h}
-\sum_h u_h .
$$
Here $D_0/(2aAB)\to1$. Minimize at $u_h=2x_h y_h/(d_h(1-2\eta))$ to get
$$
\frac{x_1y_1+x_2y_2+x_3y_3}{\alpha}+\frac G2
\le\frac{(1-s)(1-2\eta)}4. \tag{5}
$$
Zero-product terms contribute zero.

## 4. Using the single excess

An unchanged prime $u$ at $f$ contributes only $o(x)$ to the logarithm. Indeed it is absent at $e$, so $V=p^D$ for $D=O(x)$ and $u^{\nu_u(X_f)}\mid p^D-\epsilon$. Lifting on $(p^2)^D-1$ gives the assertion also for $u=2$. Consequently
$$
T_0=x_1+x_2=(1-z-c)/2,\quad y_1=2x_1+z,\quad y_2=2x_2,
\quad x_3=1-\eta-T_0,\quad y_3=c .
$$
Expanding the first three products in (5) gives
$$
4\sum_{h=1}^3 x_hy_h=1-z-z^2/4+3c(z+c)-4\eta c+4(\Delta+z/4)^2 .
$$
This proves (2). Dropping positive terms first shows $\alpha(1-s)(1-2\eta)\ge .989975-4\eta c$, so $\alpha(1-s)\ge .989975$ since $2c\le.02$ and $\eta\ge0$. This proves (1) and the sign claim. Finally $96/97<.989975$.
