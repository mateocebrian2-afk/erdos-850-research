# Erdős #850 | Eight changing primes force a restriction on the common exponent

27 December 2026 · Proposed partial results for public review

Mateo Cebrián Fraile directed the research. OpenAI ChatGPT (Codex, GPT-6) developed the arguments and implemented the checks. Independent mathematical review is pending.

## 1. Statement

Let $M>N\ge3$ be integers. For $h=-1,0,1$ put $X_h=N+h$, $Y_h=M+h$, and assume $X_h,Y_h$ have the same prime divisors at each shift. Choose consecutive shifts $i<j$, and let $k$ be the remaining endpoint. Write
$$
g_h=\gcd(X_h,Y_h),\qquad F_h=Y_h/\gcd(Y_h,X_h^2),\qquad Z=F_i F_j.
$$
Throughout assume
$$
Z\le M^{1/100},\qquad n=X_k=g a^2,\qquad m=Y_k=g b^2,\qquad
g=g_k,\qquad 1\le a<b,\quad\gcd(a,b)=1.
$$
Thus the ratio at $k$ is a rational square. Let $T$ count distinct primes whose multiplicity differs at some shift, counting each prime once. Define
$$
s=\gcd_{p\mid ab}\nu_p(ab)=\tfrac12\gcd_{p\mid g}|\nu_p(m)-\nu_p(n)|.
$$
This is the largest common power exponent of $a,b$.

**Proposed results, all under the same bound on $Z$.**

| Condition | Consequence |
|---|---|
| A square at $k$ | $T\ge8$ by PR 112 |
| $T=8$ | Every prime divisor of $s$ is at least **101** |
| $T\le9$ | Every prime divisor of $s$ is at least **53** |
| $3\mid s$, equivalently a sixth power at $k$ | **$T\ge12$** |

In particular for eight changes, no integer from 2 through 100 divides all the half-changes at $k$. This allows $s=1$. If $s>1$, each of four specified rising primes at $i,j$ is $1\bmod 2s$, with exact orders determined in §5. [Sign restrictions](PARITY.md) also apply for $s=1$.

The proof first shows that each of the four groups of rising primes at $i,j$ contributes more than $M^{1/5}$ in the lower entry and $M^{2/5}$ in the upper entry. This forces a prime outside the two short factors of every odd power decomposition. Two small, exact enumerations then rule out the remaining cases for the bounds 101 and 53. [The sixth-power proof](SIXTH.md) uses an additional polynomial certificate, improving $Z\le M^{1/300}$ in PR 113 to $Z\le M^{1/100}$.

These are restrictions on hypothetical matches. Neither the general square case with eight changes nor Erdős #850 is settled here.

## 2. Inputs

Use [PR 112, §§2, 5, 6](https://github.com/mateocebrian2-afk/erdos-850-research/blob/0ec042293a69c1ba4372cc3a99987860863cf141/gap-signs/README.md) and [PR 113, §§1–2](https://github.com/mateocebrian2-afk/erdos-850-research/blob/230d104e7456a28f8bb4eedea94dbde2bc53941d/gap-extremes/README.md). In particular $2\mid s$ requires ten changes by the fourth-power result. Write
$$
\begin{gathered}
\Delta=M-N,\quad t_h=h-k,\quad d=\Delta/(g_i g_j),\quad
c_h=g_h/\gcd(g_h,Y_h/g_h),\\
R=W/Z=\Delta^2/(Y_iY_j),\qquad W=d^2c_ic_j<Z.
\end{gathered}
$$
Here $g_i,g_j$ are coprime divisors of $\Delta$, $d$ is integral, $g\mid 2d$, $\gcd(g_i g_j,g)\le2$, $c_hY_h=F_hg_h^2$ and $t_it_j=2$.

Put $r=\nu_p(X_h)$, $w=\nu_p(Y_h)$. There are four distinct primes witnessing falls $r>40w$ at $i,j$ and both a rise $w>100r$ and a fall $r>100w$ at $k$. The first two divide $c_i,c_j$, respectively, the last two divide $g$. Therefore
$$
g\ge6,\qquad g c_h\ge30,\qquad
4Z>4W\ge c_i c_j g^2\ge 2^2 3^2\cdot5\cdot7,\qquad M\ge Z^{100}>2^{800}.
$$

## 3. Large contributions from both signs

Assign each prime of $g_h$ at $h=i,j$ to the sign of larger valuation in $b-a,b+a$, breaking ties toward $+$. In each group retain all rises $w>r$, discarding 2 if it also changes at $k$. These four groups are disjoint from one another and from the four witnesses of §2. For each group separately we prove
$$
\boxed{\prod p^r>M^{1/5},\qquad \prod p^w>M^{2/5}.} \tag{1}
$$
With $T=8$ each group consists of one prime. Even for arbitrary $T$, if only $3r/2<w<5r/2$ are retained, the bounds hold with exponents $17/100$ and $34/100$.

### A rational equation

Fix $u=b+a$ or $b-a$ and put
$$
L=g u^2,\qquad U=Y_i/L,\quad V=Y_j/L,\qquad D_h=\gcd(Y_h,L).
$$
The factor with the other sign equals $\Delta/(g u)$. Since $t_jY_i-t_iY_j=m$, we have $(1+\sqrt{RUV})^2=4(t_j U-t_i V)$. Thus
$$
\left(Z+WUV-4Z(t_jU-t_iV)\right)^2-4WZUV=0. \tag{2}
$$

For a projective rational coordinate $[x:y]$ in coprime integers use height $\log\max(|x|,|y|)$. Fixing one coordinate of height $H$ in (2), after homogenizing separately, leaves a nonzero binary quadratic. For a finite nonzero coordinate a square cannot be a nonzero multiple of the product of the other two homogeneous coordinates. At zero and infinity the constant and top terms suffice.

Both corner coefficients of the quadratic are squares, at most $81Z^2 e^{2H}$. The middle coefficient is at most $(2\cdot9\cdot5+4)Z^2e^{2H}$ in absolute value, since $|t_i|,|t_j|$ are 1 and 2 in some order. If one root is rational the other is rational, allowing infinity and repeated roots. By Gauss's lemma the form is an integer times two primitive integral linear factors. The maximum absolute coefficient is at least the product of the maximum norms of these factors. Indeed the two summands in the middle have nonnegative product since the two corners do. Hence the sum of the root heights is at most
$$
2H+K,\qquad K=\log(96Z^2).
$$

Start with the higher coordinate height $H_0$ and then the lower $H_1$. Repeatedly keep the latest coordinate and replace the preceding one by the other root, alternating variables. Then $H_{j+1}\le2H_j-H_{j-1}+K$. Writing $S=H_0+H_1$, six steps of the height sequence give
$$
0\le H_6\le6S-11H_0+15K.
$$

### Bounding the sum of heights

For $G_h=\gcd(g_h,u)$ we have $G_i G_j\ge u/d$, since $u\mid d g_i g_j$. Also $D_h\ge G_h^2/c_h$ since $G_h^2$ divides both $L$ and $c_h Y_h$. Thus $D_iD_j\ge u^2/W$. Consequently
$$
e^S\le\max(M+1,L)^2 gW/L\le 5g M Z .
$$
For $L\ge M+1$ use $L\le4m$, and otherwise use $L\ge\Delta^2/(4m)\ge W(M-1)^2/(4mZ)$.

As $c_h<4Z/(g^2 c_{h'})\le 2Z/(15g)$ for the other shift $h'$, the two bounds give
$$
H_0+\log(8c_h)
\le \tfrac6{11}\log M+\tfrac{47}{11}\log Z
+\log\left((5g\cdot96^{5/2})^{6/11}\,\frac{16}{15g}\right).
$$
The last factor is largest at $g=6$ and less than $2^{37/4}$. Using $M/(M-1)<17/16<2^{1/8}$ and $2<M^{1/800}$, the total coefficient after adding $\log(M/(M-1))$ is at most
$$
6/11+47/1100+37/3200+1/6400=42233/70400<3/5.
$$
Since $e^{H_0}\ge (M-1)/D_h$, we have $D_h/(8c_h)>M^{2/5}$ for **both** shifts.

### Converting to prime powers

All nonrising contributions to $D_h$ divide $c_h$. At a rise, $\nu_p(\Delta)=r$ and $L\mid\Delta^2$, so $\nu_p(D_h)\le\min(2r,w)$. An odd prime in $D_h$ divides $u$ since $\gcd(Y_h,g)\le2$. A rising 2 assigned to the other sign has $\nu_2(u)\le1$. If $\nu_2(g)\le1$ it contributes at most 8, and otherwise $r=1$ by the endpoint overlap. A rising 2 that also changes at $k$ has $r=1$ by PR 112, §6. Hence $D_h\le8c_h\prod\min(p^{2r},p^w)$ over the retained group, proving (1).

If the window is imposed as well, a discarded rise with $w\le3r/2$ costs at most its contribution to $c_h^3$, and one with $w\ge5r/2$ costs at most its contribution to $F_h^4$. Thus $D_h\le8c_h^3F_h^4\prod\min(p^{2r},p^w)$ for the window. Apply $c_h^2 F_h^4\le Z^6$ to obtain the stated exponents.

## 4. A prime outside the short factors in every group

Suppose an odd integer $\ell\ge3$ divides $s$ and write $a=A^\ell$, $b=B^\ell$. Put
$$
C_-=B-A,\quad C_+=B+A,\quad C=C_- C_+=B^2-A^2.
$$
For each of the four groups in §3 there is a rising prime **outside the prime divisors of $C$**. Indeed the product of $p^r$ for the primes of one group dividing $C$ is at most $4\ell C_\pm$ with that group's sign. Here are the details.

* For any such odd prime the sign must agree with the factor it divides, since $\ell$ is odd and $A,B$ are coprime. The binomial lifting formula gives $\nu_p(b^2-a^2)=\nu_p(C)+\nu_p(\ell)$. For clarity, an exponent coprime to $p$ preserves the valuation of a difference of two units, and raising to the $p$-th power adds one by the binomial theorem.
* If 2 divides $C$, the individual valuations of $B\pm A$ are preserved under the odd powers, and the smaller is one. Thus using just the assigned factor loses at most 2.
* Each retained power $p^r$ divides $\Delta=g(b^2-a^2)$ with exact valuation $r$. The factor coming from $g$ is at most 2 in total since $\gcd(g,g_h)\le2$.

Now $B<M^{1/(2\ell)}$ and $\ell<\log M$ because $b^2<M$. Hence $4\ell C_\pm<8(\log M)M^{1/6}<M^{1/5}$, the last inequality following at $M=2^{800}$ and then by monotonicity of $M^{1/30}/\log M$. This proves the assertion by (1).

If $T=8$, there is no retained rise dividing $C$. If $T\le9$, at least one sign has no retained rise dividing $C$ across the pair. In particular, with $J$ as in the table,
$$
gJ\le \eta\,d c_i c_j,\qquad
W\ge \frac{g^2 J}{2\eta}. \tag{3}
$$

| Hypothesis | $J$ | $\eta$ |
|---|---|---:|
| $T=8$ | $C$ | 2 |
| $T\le9$ | $B-A$ | 4 |

To verify the first inequality start with $gJ\mid\Delta=d g_i g_j$ for the full factor or the missing sign factor. Nonrising powers of $g_i g_j$ divide $c_i c_j$. At any retained rise outside $C$ the prime is coprime to the short factor and can appear in $g$ only at 2. For the second row, a retained rise from the other sign can overlap the missing sign only at 2, to valuation at most one in the missing factor. If 2 was discarded because it changes at $k$, it contributes at most 2 to the rising part of $g_i g_j$. More explicitly, at the only possible common prime 2 the part of $g_i g_j$ used by $g$ costs at most 2, and the other sign can cost at most one additional factor 2. In the second row replace the missing factor by the smaller $B-A$ **after** the size bound. The second inequality follows by $d\ge g/2$.

## 5. The common exponent and the finite check

Set $j_0=2$ in the first row of (3) and $j_0=1$ in the second, so $J=B^{j_0}-A^{j_0}$. Put $K_0=200\eta$. As $Y_i Y_j>(99/100)m^2$,
$$
\frac{99g^2 (B^{j_0}-A^{j_0})}{K_0(1-(A/B)^{2\ell})^2}
<Z\le M^{1/100}<(2g B^{2\ell})^{1/100}. \tag{4}
$$
This inequality holds at every eligible odd divisor, with no upper bound on that divisor.

Test the first row up to $\ell_0=97$ and the second up to $\ell_0=47$. Increasing $\ell$ to $\ell_0$ only decreases the left side and increases the right side. By $1-v^r\le r(1-v)$ for $0<v<1$ and integer $r\ge1$, (4) implies
$$
99^{100}g^{199} B^{100j_0-2\ell_0}
< 2(K_0\, 2\ell_0/j_0)^{100}. \tag{5}
$$
In each row the exponent of $B$ is six. With $g\ge6$, (5) forces $g<30$ and $B<2^{80}$. These two numerical comparisons are checked by integer powers in [check.py](check.py).

Every prime of $AB$ divides $g$ by matching at $k$. The integer $g$ has at least two prime divisors by §2 and fewer than three by $g<30$. Both $A,B$ exceed one since the two opposite changes occur at $k$. Hence $A,B$ are positive powers of those two different primes. The program enumerates both powers below $2^{80}$ and sorts each pair. It tests (4) at $\ell_0$ with the middle term $Z$ eliminated. For every survivor it takes **all** odd $\ell$ from 3 to $\ell_0$ and both $k=\pm1$, computes $n=gA^{2\ell}$ and $m=gB^{2\ell}$ and checks the actual $Z^{100}\le m-k$ by integer gcds.

| $\ell_0$ | Tuples $(g,A,B)$ tested | Retained | Oriented cases | Surviving |
|---:|---:|---:|---:|---:|
| 97 | 32,172 | 1 | 96 | 0 |
| 47 | 32,172 | 11 | 506 | 0 |

For 97 the sole retained tuple is $(6,524288,531441)$. There is also a short check for it. For odd $\ell$ one has $n\equiv-1$ and $m\equiv1\bmod5$, so exactly one center is divisible by 5 for either orientation. Together with the fourth-power exclusion, the table proves the restrictions on $s$ in §1.

**Orders when $T=8$ and $s>1$.** Write $a=A^s,b=B^s$ using the maximal $s$, now known to be odd. For each of the four rising primes $p$, the order of $(B/A)^2$ modulo $p$ divides $s$. If it is a proper divisor, it divides $s/\ell$ for some prime $\ell\mid s$. This puts $p$ in the short factor $B^{2s/\ell}-A^{2s/\ell}$, contrary to §4 applied to that $\ell$. Thus its order is $s$. This excludes 2 and implies $p\equiv1\bmod 2s$. The order of $B/A$ itself is $s$ at the minus sign and $2s$ at the plus sign.

## 6. Reproduction and limits

Run `python3 check.py` (standard library) and `python3 sixth.py` (SymPy) in this directory and compare with [check.log](check.log) and [sixth.log](sixth.log). The first program checks the numerical constants, 2,280 synthetic evaluations of the normalized coordinates and both finite exclusions. The synthetic examples need not be matches. The second program supplies the exact polynomial certificate for [sixth powers](SIXTH.md).

The large-prime condition on $s$ leaves in particular the possibility that the half-changes are coprime. The bounds depend on a square ratio at the omitted endpoint and on the stated restriction on $Z$.
