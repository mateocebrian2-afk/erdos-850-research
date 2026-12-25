# A simultaneous obstruction to opposite multiplicity changes

25 December 2026 · Erdős #850 · Computer-assisted proof proposed for review

Use the notation of [MULTIPLICITY_GAP.md](MULTIPLICITY_GAP.md). In two triples with matching supports at corresponding positions, the two selected ratios are $R=Y_j/X_j=p^a$, $U=Y_i/X_i=q^b$ with prime bases. Put $v=\nu_p(X_j)$, $w=\nu_q(X_i)$, $\Lambda=\max(a/v,b/w)$ and $P=R+U-2$. Let $A=X_k$, $B=Y_k$ at the remaining position.

**Proposed theorem.** If $\Lambda\le8$, then

$$
 \boxed{\frac{A}{\gcd(A,B^4)}\;\frac{B}{\gcd(B,A^{20})}>P^{1/100}.} \tag{1}
$$

Previously the separate tests forced one prime to lose more than two thirds of its multiplicity and another to increase its multiplicity by a factor exceeding 16. Here the two changes are tested on **one polynomial**. If every prime satisfies

$$
 \nu_\ell(A)\le4\nu_\ell(B),\qquad \nu_\ell(B)\le20\nu_\ell(A),
$$

then $\Lambda>8$. In particular the two minimal changes $4\to1$ and $1\to17$ are impossible together if all other primes stay within these same bounds. More generally the product in (1) measures excess beyond these bounds. At least one prime must satisfy $\nu_\ell(A)>4\nu_\ell(B)$ **or** $\nu_\ell(B)>20\nu_\ell(A)$. The proof does not force both stronger changes.

Together with [the proposed general bound](QUARTER_BOUND.md), this leaves only $29/4<\Lambda\le8$ and the excess in (1) for a possible exception to the strict bound above 8. Neither explicit theorem requires the asymptotic argument in §5.

## 1. Set-up

Take the normal orientation of [MULTIPLICITY_GAP.md, §1](MULTIPLICITY_GAP.md) and its estimates. Thus $d=j-i$, $z=2X_j/d-1$, $h=U-R$, $P=zh$, $z_0=(i+j-2k)/d$. For endpoints $j=2,i=0$ and $z_0=0$. Otherwise $i=1$, $z_0=3$. The finite searches in [THIRD_SUPPORT.md, §4](THIRD_SUPPORT.md), together with [SEVEN.md](SEVEN.md), permit us to assume $P\ge2^{b_0}$ with $b_0=168$ for odd bases and $b_0=1000$ for one even base.

For $t=\log_P|z|$ we have $0.1\le t\le0.9$, $|z|,|h|\ge512$, $R,U\ge2^{-51/50}P$, $B\ge2^{-21/10}P^{1+t}$. At the centre $A=|z|$, and at an endpoint $A\ge2^{-51/50}|z|$. Write $\epsilon=1$ for an even base and 0 otherwise.

For $F\in\mathbb Z[Z,H]$ of $H$-degree $J$ take the two cleared substitutions from [SEVEN.md, §2](SEVEN.md) with weight $i+8j$ and order at least $n$ on both sides. At a nonzero evaluation these give a combined factor of at least $2^{-\epsilon n}(RU)^{n/8}$ from the two selected primes.

## 2. A joint local order

Put $L=\gcd(A,B^4)$ and $V=\gcd(B,A^{20})$. Use $T=A$, $S=2B$, $Z=T$, $W=T^2-1$, $c=2$ at the centre. At an endpoint use $T=dA$, $S=dB$, $Z=2T+3$, $W=(T+1)(T+2)$, $c=1$. The two position equations give $hX_i X_j=d(B-A)$, so that $H=(S-cT)/W$ evaluates to $h$ in either chart.

Require every monomial $T^i S^j$ in $W^J F(Z,(S-cT)/W)$ to satisfy both inequalities

$$
 4i+j\ge r,\qquad i+20j\ge s.
$$

Put $\xi=(20r-s)/79$, $\psi=(4s-r)/79$ and require $\xi,\psi\ge0$. At a common prime $\ell$ set $e=\nu_\ell(L)$, $f=\nu_\ell(V)$. Directly from the minima defining these valuations, $e\le4f$ and $f\le20e$. Thus

$$
 ie+jf=\frac{20e-f}{79}(4i+j)+\frac{4f-e}{79}(i+20j)
 \ge \xi e+\psi f.
$$

The monomial has at least this valuation since $\nu_\ell(T)\ge e$ and $\nu_\ell(S)\ge f$. This single estimate avoids counting the same prime twice. For an odd common prime $W$ is a unit and neither selected prime occurs.

At the centre the same is true at 2 when relevant. For a remaining endpoint and $\nu_2(A)=1$, the opposite endpoint is divisible by 4, as is its upper partner. Thus $\nu_2(B)=1$ and discarding this prime costs at most $\xi+\psi$. For $4\mid A$, $\nu_2(W)=1$, and clearing the denominator costs at most $J$. Neither selected base can be 2 in that case, since its lower valuation would have to be at least $(b_0-2)/8>1$ while the two selected lower entries have valuations 0 and 1. Hence the additional factor is at least

$$
 2^{-E_2}L^\xi V^\psi,\qquad
 E_2=\begin{cases}0&z_0=0,\\ \max(J,\xi+\psi)&z_0=3.\end{cases}
$$

## 3. Size comparison and separation

If (1) fails, then $(A/L)(B/V)\le P^{1/100}$. Since both quotients are at least one,

$$
 L^\xi V^\psi\ge A^\xi B^\psi P^{-\max(\xi,\psi)/100}.
$$

Combining all factors gives $|F(z,h)|\ge 2^{-C}P^D$ for a nonzero value, with

$$
 D=n/4+t\xi+(1+t)\psi-\max(\xi,\psi)/100,
$$

$$
 C=(51/50)(n/4)+\epsilon n+(21/10)\psi+E_2+
 \begin{cases}0&z_0=0,\\(51/50)\xi&z_0=3.\end{cases}
$$

The [verifier](check_joint.py) checks for each polynomial $F=\sum c_{ij} Z^iH^j$ at both ends of its interval

$$
 \Delta_{ij}=it+j(1-t)-D<0,\qquad
 \sum_{i,j}|c_{ij}|\,2^{b_0\Delta_{ij}+C}<1.
$$

By linearity and convexity this contradicts the nonzero lower bound throughout the interval. Each interval has two polynomials. As in [THIRD_SUPPORT.md](THIRD_SUPPORT.md), their resultant in $H$ is nonzero and has no integer root with $|Z|\ge5$. Both cannot vanish since $|z|\ge512$. This proves (1).

## 4. Data and reproduction

| Bases | Remaining position | Data | Intervals | Polynomials |
| --- | --- | --- | ---: | ---: |
| Odd | Centre | [168](joint_168_0.json) | 9 | 18 |
| Odd | Endpoint | [168](joint_168_3.json) | 16 | 29 |
| One even | Centre | [1000](joint_1000_0.json) | 5 | 10 |
| One even | Endpoint | [1000](joint_1000_3.json) | 8 | 16 |

The parameters are $[4,20,b_0,\epsilon,z_0]$ and rows have the form $[l,h,[n,r,s,i],[n',r',s',j]]$ for $[l/100000,h/100000]$. Polynomial indices begin at zero and terms are $[i,j,c_{ij}]$. Integer kernels and scaled lattice reduction were used to find the data. The verifier expands both local orders directly, with exact rational size bounds and resultants via [check_seven.py](check_seven.py) and [check_third.py](check_third.py). Use Python 3, python-flint 0.9.0 and enabled assertions. See the [log](check_joint.log) and the earlier finite search commands in [SEVEN.md](SEVEN.md) and [THIRD_SUPPORT.md](THIRD_SUPPORT.md).

~~~sh
python3 check_joint.py > /tmp/check_joint.log && diff -u check_joint.log /tmp/check_joint.log
~~~

## 5. Separate asymptotic consequence

Assuming the proposed [multiplicity polygon inequality](MULTIPLICITY_POLYGON.md), the simultaneous conditions $A\mid B^4$ and $B\mid A^{20}$ give effective finiteness for every fixed rational cutoff $\Lambda\le\lambda<808/47$.

Indeed every valuation pair, scaled by $\log_P\ell$, lies in the cone generated by $(4,1)$ and $(1,20)$. Split each vector into its nonnegative components on the two rays. This cannot increase the polygon sum $E$, since the minimum of two linear forms is superadditive in each argument separately. Merge proportional vectors on each ray, which preserves the split sum. For $a_*=\log_P A$ and $b_*=\log_P B$ the total coefficients on the rays are $u=(20a_*-b_*)/79$ and $v_*=(4b_*-a_*)/79$. Hence

$$
 E\ge4u^2+2uv_*+20v_*^2
 =\frac{20a_*^2-2a_*b_*+4b_*^2}{79}.
$$

Using $a_*=t+o(1)$ and $b_*=1+t+o(1)$ yields

$$
 \frac2\lambda\le \frac{73t-101t^2-4}{79}+o(1)\le\frac{47}{404}+o(1).
$$

All error bounds here are effective in the sense of the cited argument. This is a sufficient finiteness threshold. The explicit exclusion in §§1–4 does not extend to $808/47$ on the basis of this calculation.

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and generated the certificates under Mateo's direction. Independent mathematical review is pending. The unrestricted strict bound above 8 remains open.
