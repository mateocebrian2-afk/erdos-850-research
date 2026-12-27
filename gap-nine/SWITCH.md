# An additional restriction on the selected change at the square endpoint

Assume [the main hypotheses](README.md) with nine primes in total, one prime $p\in\{2,3\}$ selected at $k$, and the other prime $u$ the only unchanged one. Assume also that 5 is absent. These restrictions on the small primes hold eventually in the nine-prime case with a selected small prime at $k$ by [FORMS](FORMS.md).

## 1. An unchanged prime away from the selected position

If $u$ occurs at $h\ne k$ with common exponent $r$, then
$$
u^r\le64(\log M)^2.
$$
Write $t=|h-k|$, $R=r-\nu_u(t)$. The claim is immediate if $R=0$. Otherwise, apart from $p$ and the other selected prime $Q$ at $k$, the only possible factor at $k$ is $u$, whose contribution cancels exactly against the $u$-part of $t$. If $p=2$ and $t=2$, both entries at $k$ are even since the selected change occurs there. Thus $n/t,m/t$ are monomials in $p,Q$ with nonnegative exponents. The two exponent vectors are strictly ordered in opposite directions in their two components. Their determinant has absolute value $0<D<(2\log M)^2$. As in (2) of the main note, elimination of $Q$ yields
$$
p^{2D}\equiv1\bmod u^R.
$$
Lifting gives $u^R\le(p^2-1)D$ since $3^2\equiv1\bmod8$ and $2^2\equiv1\bmod3$. This proves the bound, including $u=2$ at both even endpoints.

## 2. A switch when 2 rises at the square endpoint

Suppose now that 2 is the selected **rise** at $k$ and that $\nu_2(n)=1$. This forces a switch of the endpoint divisible by four. Then **3 cannot be in the center**. More precisely, if $3\nmid g$, it must be at the opposite endpoint, and
$$
n=2q^l,\quad m=2^{2A+1}q^v,\quad
l\ \text{prime},\quad l>198v,\quad q-k=2^s 3^e,\quad s\ge2,\ e\ge1,\quad 3^{e-1}\mid A.
$$
Here $q>5$ is the other selected prime at $k$. The case $3\mid g$ is outside this refinement.

To prove this, assume $3\nmid g$. The displayed shapes of $n,m$ follow from the support at $k$, with $l>v\ge1$ and $l-v$ even. We have $g=2q^v$. By [PR 112, §2](../gap-signs/README.md), writing $d=(M-N)/(g_i g_j)$, we have $q^v\mid d$ and $Z>d^2 c_i c_j\ge2q^{2v}$ since the two selected falls contribute to $c_i c_j$. Now $2q^l=n\ge Z^{99}/4$ gives $l>198v$.

By the [odd-part rule for the switch](../gap-escape/PARITY.md), the odd part of either entry at an endpoint $\sigma$ is $\sigma\bmod4$. Thus $q^l\equiv k\bmod4$. If $k=-1$ this forces $l$ odd. If $k=1$ the same conclusion follows from [PR 115, individual powers](../gap-escape/ENTRIES.md) applied to $n/2$. Consequently $q\equiv k\bmod4$, and every prime divisor of $l$ is at least 53 by that same result.

At $h=-k$ we have $X_h=2(q^l-k)$. Every odd prime there except possibly 3 has its full lower power greater than $M^{1/5}$, by the two retained rises and the selected fall. For a proper divisor $j$ of $l$, any odd prime of $q^j-k$ has full power in $X_h$ at most
$$
(l/j)(q^j-k)\le 2x(2M)^{1/53}<M^{1/5},\qquad x=\log M .
$$
Here $l/j$ is odd, so the first inequality on that power is lifting. The last comparison holds at $x=800\log2$ and improves thereafter. With $j=1$ this proves $q-k=2^s3^e$ for $s\ge2$, $e\ge0$. If $1<j<l$ divides $l$, the quotient $(q^j-k)/(q-k)>1$ is odd and coprime to 3. Indeed if $3\mid q-k$ the geometric sum reduces to $j$ modulo 3 after writing the quotient in terms of $kq$, and otherwise $kq\equiv-1\bmod3$. This contradicts the preceding restriction. Thus $l$ is prime.

The odd part of $X_h$ is $3^e\Phi_l(kq)$, where $\Phi_l(T)=1+T+\cdots+T^{l-1}$. Since $kq\equiv1\bmod4$, the odd-part rule gives $3^e l\equiv-k\bmod4$. Each prime of $\Phi_l(kq)$ has order $l$ for $kq$, since a divisor also dividing $kq-1$ would have to be $l$ and $l\nmid q-k$. These primes are $1\bmod 2l$. Matching and the unchanged exponent at 3 give
$$
4^A q^v-k=Y_h/2\equiv 3^e\bmod 2l.
$$
If $e=0$ and $k=-1$, then $l\mid4^Aq^v$, so $l=q$, inconsistent with $l\equiv1$ and $q\equiv-1\bmod4$. If $e=0$ and $k=1$, primality of $q=2^s+1>5$ forces $s$ to be a power of two at least four, since an odd factor of $s$ gives a factorization. Hence $q\equiv2\bmod5$. Now $l\equiv3\bmod4$ implies $n=2q^l\equiv1\bmod5$ and $5\mid N$, again impossible.

Thus $e\ge1$ and 3 occurs at $h$. Finally $v$ is odd and $q^v\equiv k\bmod3^e$, so $3^e\mid4^A-1$ and lifting gives $3^{e-1}\mid A$. This treats one orientation of the switch only.
