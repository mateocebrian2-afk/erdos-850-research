# What a cap at one endpoint forces elsewhere

26 December 2026 · Erdős #850 · Proposed partial results for review

Write $M>N\ge3$, $X_i=N+i$, $Y_i=M+i$ with $i=-1,0,1$. Assume matching prime supports term by term and denote the valuations by $r,s$ respectively. Let $L_i$ be the maximum of $s/r$ at position $i$. Use $L_i=1$ if necessary for an empty support.

## 1. Conditional restrictions

Suppose $2r\le5s$ everywhere. Fix an endpoint $i$ and write $j=-i$. We obtain
$$
\boxed{ L_i\le10/3\ \Longrightarrow\ \big(L_0>7/2\ \text{ and }\ \max(L_0,L_j)>16/3\big).}
$$
Under the same hypothesis on $i$, if $L_0\le4$ then $L_j>11$. Two more alternatives are given below.

The [companion proof](BOTH_ENDPOINTS.md) gives $L_i>3$ and excludes the capped case for $N\le2^{27}$. Thus the capped endpoint itself must have a prime with $3r<s\le10r/3$. In particular $r\ge3$ and $s\ge10$. This is an upper entry divisible by a tenth power, together with a sixth power at some other position. This does not exclude the capped case.

### Notation and lower estimates

Set $z=N-1\ge2^{27}$. The case of smaller $z$ is covered above. Use
$$
 g_k=\gcd(X_k,Y_k),\quad a_k=X_k/g_k,\quad b_k=Y_k/g_k,\quad
 u_k=\gcd(g_k,b_k),\quad w_k=\gcd(g_k^2,b_k),
$$
$$
 G=\prod_k g_k,\quad A=\prod_k a_k,\quad t=2(M-N)/G,\quad
 q=t/2,\quad h=u_i,\quad v=u_0,\quad w=u_j .
$$
Here $t\ge1$ is an integer since only the endpoint gcds can overlap, by at most 2. Each $u_k\ge2$ by matching and $Y_k>X_k$. As in [the endpoint lift](ENDPOINT_LIFT.md), $g_k\ge X_k^{2/5}u_k^{3/5}$. If $L_i\le10/3$, then $s-r\le7r/3$ at every rise there, so
$$
 h\ge b_i^{3/7},\qquad w_i\ge b_i^{6/7}.
$$
Indeed the exponents on the left are $\min(r,s-r)$ and $\min(2r,s-r)$ at rises. The gap identity gives
$$
 b_i>qg_0g_j\ge q z^{4/5}(vw)^{3/5}.
$$
Using this to bound $h$ yields
$$
 b_0>q z^{4/5}(hw)^{3/5}>
 q^{44/35} z^{176/175}v^{27/175}w^{132/175}. \tag{1}
$$
The estimate for $b_j$ interchanges $v,w$ in the last expression.

### The linear factor

We have $v w_i\mid 2A-t-3itN$ by Section 1 of [the endpoint lift](ENDPOINT_LIFT.md). Indeed $w_i$ divides the linear factor, $v$ divides both $2A-t$ and $N$, and the two divisors are coprime. A zero would imply $2A=t(3N+1)$, hence $(3N+1)\mid N^3-N$. But $27(N^3-N)\equiv8\bmod(3N+1)$, impossible. Therefore
$$
 v b_i^{6/7}\le |2A-t-3itN|.
$$

If $A\ge24tN$, the right side is at most $(17/8)A$. Using $A\le(z+2)^{9/5}(vwh)^{-3/5}$ and the bound on $h$ gives
$$
 v^{8/5} w^{3/5} b_i^{39/35}<(213/100) z^{9/5}.
$$
If $A<24tN$, the right side of the linear-factor estimate is below $52tz$. Inserting the lower bound on $b_i$ in the two cases gives
$$
\begin{aligned}
 v^{397}w^{222}&<(213/100)^{175} z^{159}(2/t)^{195}
 &&(A\ge24tN),\\
 v^{53}w^{18}&<52^{35} z^{11} 2^{30} t^5
 &&(A<24tN).
\end{aligned}
$$

### Eliminating the parameters

Put $V=27\log_z v$, $R=27\log_z w$, $\tau=27\log_z t$, $\ell=27\log_z 2\le1$. Then $V,R\ge\ell$ and $\tau\ge0$. Since $(213/100)^{175}<2^{191}$ and $52^{35}<2^{200}$, one of the following must hold:
$$
 397V+222R<4293+386\ell-195\tau,\qquad
 53V+18R<297+230\ell+5\tau. \tag{2}
$$
Under a cap $L_0\le L$ with $L\ge2$ we have $b_0\le v^{L-1}$ by comparing prime exponents. Thus (1) gives
$$
 (175L-202)V-132R>4752+220(\tau-\ell).
$$
For $L=7/2$ this implies $(821/2)V>4664+220\tau$. But (2) requires either $397V<4457-195\tau$ or $53V<509+5\tau$, both impossible.

Now impose $L_0\le L$ and $L_j\le K$ with $L,K\ge2$. Define $a=175L-202$, $b=175K-202$, $H=4532+220\tau$. We have $aV-132R>H$ and $bR-132V>H$. In the table $ab>132^2$, so
$$
 V>\frac{H(b+132)}{ab-132^2},\qquad R>\frac{H(a+132)}{ab-132^2}.
$$
Each row contradicts both alternatives of (2). The last two columns give strict integer lower bounds at $\tau=0$ from these fractions. The coefficients of $\tau$ are positive in the first column of bounds and exceed five in the second.

| Excluded center cap $L$ | Simultaneous opposite cap $K$ | $397V+222R$ | $53V+18R$ |
| ---: | ---: | ---: | ---: |
| $16/3$ | $16/3$ | 4680 | 536 |
| $4$ | $11$ | 4724 | 591 |
| $15/4$ | $16$ | 4731 | 605 |
| $9/2$ | $7$ | 4814 | 577 |

## 2. A product inequality allowing arbitrary falls

Drop both the cap and the fall hypothesis. Set
$$
 F_3=\prod_i\frac{Y_i}{\gcd(Y_i,X_i^3)},\qquad D_K=\prod_{i,p}p^{(r-Ks)_+}.
$$
For every real $K\ge2$ we obtain the effective estimate
$$
 \boxed{F_3 D_K^{2/K}> M^{2/K}/26.}
$$
This part has no computational input. Put $C=G/\prod u_k$, $B=\prod w_k$. Since $w_k\le u_k^2$ and $\gcd(Y_k,X_k^3)=g_kw_k$,
$$
 F_3=\frac{M^3-M}{GB}>\frac{M^2t}{2B}>\frac{C^2t^3}{8}.
$$
Here $B\le(G/C)^2$ and $G=2(M-N)/t$. Moreover $w_0\mid v^2$, and the endpoint linear factors above show that $B$ divides the nonzero integer $(2A-t)^2-9t^2N^2$. Thus $B\le\max(4A^2,9t^2N^2)$.

If $B\le4A^2$, combining $F_3>M^2t/(8A^2)$ with the bound involving $C$ gives $F_3>MCt^2/(8A)$. As $A\le D_2 C$ by comparing prime exponents, $F_3D_2>M/8$. Otherwise $F_3>M^2/(18tN^2)$. Use $N^3\le3AM/t$ from $N^3-N=AG$ to obtain
$$
 F_3^{3/2}>\frac{M^2}{3\cdot18^{3/2}\sqrt t A}.
$$
Multiplying by $\sqrt{F_3}>Ct^{3/2}/\sqrt8$ gives $F_3^2D_2>M^2t/648$. As $D_2\ge1$ and $648<26^2$, we always have $F_3D_2>M/26$.

Finally $D_2\le D_K C^{K-2}$ by comparison at each fall. From $C<\sqrt{8 F_3}$ we get $F_3^{K/2} D_K>M/(26\cdot8^{(K-2)/2})$. Taking the power $2/K$ proves the assertion.

[Exact checks](check_endpoint_alternative.py) · [Log](check_endpoint_alternative.log). The checks concern the numerical constants, the elimination and local exponent identities. Independent mathematical review is pending.

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument under Mateo Cebrián Fraile's direction.
