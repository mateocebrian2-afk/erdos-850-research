# The two smallest aligned representations for index one

27 December 2026 · Companion to [the four auxiliary indices](README.md)

## 1. Two groups of divisors of the fundamental unit

Use the notation of the main note, and assume the original index $r=1$, so
$$
\theta=Y_i+Y_j+2\sqrt{Y_iY_j}
$$
is the least totally positive unit greater than one in the full ring of $K=\mathbb Q(\sqrt D)$, $D=\operatorname{sf}(Y_iY_j)$. Write $Y_h=d_h z_h^2$ with $d_h$ squarefree for $h=i,j$, so $D=d_i d_j$.

Every odd $p\mid B_h$ is unramified in $K$ and divides $z_h$. In fact, for the sign $\sigma_i=1,\ \sigma_j=-1$,
$$
\nu_{\mathfrak p}(\theta-\sigma_h)=\nu_p(X_h)
\quad\text{for every }\mathfrak p\mid p,
$$
with $\nu_{\mathfrak p}(p)=1$. This follows from $(\theta-\sigma_h)^2=4\theta Y_h$. The two products $B_i,B_j$ are coprime. In particular the rational integer
$$
\frac{\theta-\theta^{-1}}{\sqrt D}=4 z_i z_j
$$
is divisible by $B_iB_j$. By Theorem B of the main note, at the proposed $8/55$ limit the **odd squarefree** divisor supplied this way has log size at least $(481/605-o(1))H$, with at least $(149/484-o(1))H$ for each sign. Using only the older valuation-product input, the corresponding numbers at $11/112$ are $431/784$ and $331/1568$. These statements retain the dependencies in the main note.

## 2. A separation in the same residue classes

The rest is elementary and requires no limiting coefficient. Put
$$
U=d x_0^2,\quad V=e y_0^2,\quad Q=V-U=Z(1-R),\qquad
h=\frac{1+\sqrt R}{1-\sqrt R},
$$
where $d,e$ are squarefree. Since $U,V$ are coprime, $de=D$ by $UV=Z^2(X_iX_j)^2/(Y_iY_j)$. Also $Q$ is coprime to $d e x_0 y_0$.

Consider positive integers $u,v$ satisfying
$$
e v^2-d u^2=Q,\qquad
y_0 u\equiv \pm x_0 v\pmod Q . \tag{1}
$$
Only these two residue conditions are considered. For example, when $Q$ is an odd prime power and the representation is primitive, they are automatic. Indeed $v$ is then a unit modulo $Q$ and the squares of the two sides agree modulo $Q$.

**Proposition.** The values of
$$
L(u,v)=\frac{\sqrt e\,v+\sqrt d\,u}{\sqrt e\,v-\sqrt d\,u}
$$
under (1) are exactly
$$
\theta^{2a+1}/h,\quad \theta^{2a+1}h \qquad(a=0,1,\ldots),
$$
in the order displayed, interleaving the two families. In particular the two smallest values of $ev^2$ are
$$
V=Z(Y_j-\Delta)^2/Y_j,\qquad V^+=Z(Y_j+\Delta)^2/Y_j.
$$
Every later one is at least $Q\theta^3/(4h)$. When $\log Z=O(H)$ this lower bound is $M^{3-o(1)}$ or larger.

**Proof.** From $\sqrt{A_h}=\sqrt Z(\sqrt{Y_h}-\Delta/\sqrt{Y_h})$ we have
$$
L(x_0,y_0)=\theta/h,\qquad 1<h<\theta.
$$
The strict upper bound follows from $L(x_0,y_0)>1$. For the plus sign in the congruence, the quotient
$$
\frac{ev+u\sqrt D}{ey_0+x_0\sqrt D}
=\frac{evy_0-dux_0+(uy_0-vx_0)\sqrt D}{Q}
$$
belongs to $\mathbb Z[\sqrt D]$. For the scalar term multiply by $y_0$ and use the congruence and $ey_0^2-dx_0^2=Q$. It is a totally positive unit of norm one, hence $\theta^a$ for some integer $a$. Taking ratios with conjugates gives $L(u,v)=\theta^{2a+1}/h$. For the other sign apply the same proof with $-u$ and invert the result. The values greater than 1 are precisely the indicated ones since $1<h<\theta$.

Conversely, multiply $ey_0\pm x_0\sqrt D$ by any integer power of $\theta$. Since $\theta,\theta^{-1}\in\mathbb Z[\sqrt D]$ and $D=de$, the result has integer coefficients of the form $ev+u\sqrt D$. The congruence follows by multiplication and $Q=ey_0^2-dx_0^2$. Both embeddings are positive, and $L>1$ selects $u>0$. This gives all the displayed levels. The level $\theta h$ is the reflected pair, by the first computation with $\Delta$ replaced by $-\Delta$. Its two entries are integers in the same square classes, since $Z(Y_h+\Delta)^2/Y_h=A_h+4Z\Delta$. Finally
$$
ev^2=\tfrac Q4(L+L^{-1}+2)
$$
increases for $L>1$. The third level gives the stated bound. Use $h=(1+\sqrt R)^2 Z/Q<4Z/Q$ and $\theta\asymp M$ for the asymptotic statement.

This separation does not bound solutions with independently chosen signs at different prime powers of $Q$. It also allows the initial representation itself, which is the outstanding case in the application.
