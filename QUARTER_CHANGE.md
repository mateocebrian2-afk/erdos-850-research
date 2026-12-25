# A pure ratio at one of two divisible positions forces 4a ≥ 15v

25 December 2026 · Erdős #850 · Computer-assisted result proposed for review

Write $X_j=x+j$, $Y_j=y+j$, $0\le j\le2$, for positive starts $x<y$ with equal sets of prime divisors at each corresponding position. Suppose $Y_j/X_j=p^a$ for a prime $p$, and $X_i\mid Y_i$ for some other position $i$. With $v=\nu_p(X_j)$ the proposed bound is
$$
 \boxed{4a\ge15v}.
$$
For instance, $v=3$ now requires $a\ge12$ instead of 11. The second integer ratio can be composite. We use [CUBIC_CHANGE.md](CUBIC_CHANGE.md), Sections 1–4 with the corrected sign, **without** its Sections 5–6. This gives another route to $3a\ge11v$. The companion [STRICT_CHANGE.md](STRICT_CHANGE.md) excludes equality separately.

## 1. Reduction and signs

Assume $4a<15v$. The earlier $M>1$ result gives $a=3v+b$, $b>0$. Put
$$
 Q=p^v,\quad M=p^b,\quad D=Q/M,\quad E=D^3/M=p^{15v-4a}.
$$
Here $D,E$ are positive powers of $p$ greater than one. In this note $D$ denotes this quotient, not the gap between starts.

Write $j-i=eh$ with $e=\pm1$, $h\in\{1,2\}$, $X_j=mQ$, $R=MQ^3$, $U=Y_i/X_i$. As in the previous note, $|U-R|=KQ/h+e$. Expansion of $(mQ-eh)(KQ/h+e)=h(R-1)$ gives
$$
 n=\frac{h(K-m)}{Q}=e(mK-h^2MQ).
$$
By the exceptional cases in Section 2 of that note, $K>0$, $n\ne0$ and $t$ below is nonzero. Put $N=|n|$, $c=e\,\mathrm{sgn}(n)$ and $l=\min(m,K)$. Then
$$
 l(l+NQ/h)=h^2MQ+cN,\quad t=h^3M-lN,\quad Qt=h(l^2-cN). \tag{1}
$$
Since $Q/h$ has positive $p$-adic valuation, $K$ like $m$ is a unit at $p$. Hence $N,l,t$ are units there. In particular $NQ/h\le mK$ gives $N\le8MQ/(Q-2)\le16M$.

For $D>32$, $lN\le8M$ by the integer bound in Section 3 of the earlier note. Negative $t$ would give $Q\le hN\le16M$. Thus $t>0$ and $l^2\ge Q/2-N>Q/4$. First $N\le16M/\sqrt Q<Q/6$, then $l^2>Q/3$. Consequently
$$
 N^2\le192 M/D,\qquad tN^2\le129 M/D\quad(D>2^{14}). \tag{2}
$$
Indeed $QtN^2=h((lN)^2-cN^3)$, and $N^3/M^2\le192^{3/2}/(D^{3/2}\sqrt M)$, which alone need not be below $1/2$ for small $M$. We use the second bound in (2) **only for $D>2^{14}$**, where this estimate is below $1/2$.

## 2. A second integer and a square

Henceforth take $D>2^{14}$. Define $A=DN^2+2h^4$. Expanding (1) gives
$$
 w=At-h^7M=h(t^2-cN^3)/M,\qquad
 (h^4t-w)^2=N^2(Dtw+h^8 cN). \tag{3}
$$
For the square identity multiply $At=h^7M+w$ by $w$ and substitute $Mw$. If $w=0$, then $At=h^7M$. The valuation of $A$ at $p$ is that of $2h^4$, since $D$ is a power of $p$ larger than $2^{14}$. As $t$ is a unit, $M\le2h^4$ and $A\le2h^{11}<D$, impossible. Also $h^4t-w\ne0$, since otherwise $D\mid h^8 N$ against $p\nmid N$.

Thus $N\le h^4t+|w|$. By (2) and (3),
$$
 |w|\le(258t+384N)/D,\qquad N\le17t,\qquad N^3\le2193M/D.
$$
This gives $w\ge-4386/D>-1$. Since $w$ is a nonzero integer it is positive. Write $F=M/D^2=D/E$, possibly fractional. We obtain
$$
 w\le 33282 F/N^4+4386/D,\qquad wN^4\le2^{16}F. \tag{4}
$$
For the last implication absorb $4386/D\le(4386/16384)w$.

**Small $F$.** If $F<1$, $J=1/F$ is integral. Multiply $At=h^7 M+w$ by $JN^4$ and use $DN^2\equiv-2h^4\pmod A$. Thus $A$ divides $4h^{15}+JwN^4\le2^{18}$. For $F=1,2$ the same argument with $N^4$ gives $A\le(4h^{15}+2^{16})F\le2^{19}$. These bounds require no earlier estimate on $3a-11v$.

## 3. Congruence bounds for integral F

For $D>2^{14}$ and integral $F$ we have $M=D^2 F$. The identities (3) give
$$
 M\mid h(w^2-cN^3 A^2),\quad
 D\mid w^2-4h^8 cN^3,\quad
 D^2\mid w^2-4h^4 cN^3(DN^2+h^4)\quad(F>h). \tag{5}
$$
For the last assertion $D^2\mid M/\gcd(h,M)$ since $F$ is a power of $p$ and $F>h$. For the middle one use $D\mid M/\gcd(h,M)$.

All three differences are nonzero in the indicated ranges.

* The first equality would give $A\mid w$, so $A\mid h^7 M$. Its $p$-part is at most $2h^4$ and its part coprime to $p$ divides $h^7$, impossible.
* For the second, equality gives $(w-2h^4t)(w+2h^4t)=-4h^7 M w$. We have $w\equiv2h^4t\pmod D$, so the second factor has the valuation of $4h^4$ at $p$. Thus $M\mid w-2h^4t$, forcing $M\mid D$ by (3), impossible.
* For the third, equality together with the first divisibility requires $M\mid hD^2N^7$. This forces $F\mid h$, impossible.

By absolute values, $A\le(1+32/D)DN^2$, and (4),
$$
 F\le2^{33}+4N^7,\quad D\le w^2+2^{10}N^3,\quad
 D^2\le w^2+4h^4 N^3(DN^2+h^4)\quad(F>h). \tag{6}
$$

For $F>2$ split as follows.

* If $D\le2^{11}N^3$, then $wEN\le2^{27}$ by (4), and $D(wE)^3\le2^{92}$ by cubing (4) and using $D^4\le2^{44}N^{12}$. In particular $p\le2^{20}$, since otherwise $N<128$ while $D=EF\ge p^2$.
* Otherwise $w^2\ge D/2$ and $N^8 E^2\le2^{33}D$. If $D\le2^8 N^5$ this implies $N^3 E^2\le2^{41}$, so $N\le8192$ and $p\le2^{20}$ (a larger prime forces $N=1$ and $D\le256$). If $D>2^8N^5$, the last term in (6) after $w^2$ is less than $D^2/2$, so $EN^4\le2^{17}$ by (4).

It follows that $p\le2^{20}$, $E\le2^{27}$ and $D\le2^{121}$ in all integral cases, including $D\le2^{14}$ and $F\le2$. Indeed for $N\le8192$ use $F\le2^{33}+4N^7\le2^{94}$ when needed. For $N>8192$, $D>2^{14}$, only the first branch is possible, with $E<2^{14}$ and $w\le\min(2^{14}/E,F/2^{36})$.

## 4. Finite checks

In each search, the positive integral root $l$ in (1) determines $m$ for each orientation. It is $l$ when $ce>0$ and $l+NQ/h$ otherwise. We require $p\nmid m$ and integrality and equal prime sets at position $i$. The third position is tested if both positions survive.

* [Transition check](check_transition.py), $F<1$. Enumerate $D=p^d\le2^{18}$, $1<M=p^b<D^2$, using (1), the first bound of (2) above 32 and (4) above $2^{14}$. There are 23,912 parameter pairs, 39 positive roots and one two-position match. It sends $(252,254)$ to $(32256,32258)$, but the middle loses 11. This also checks the conclusion of Section 6 of the earlier note by a shorter route.
* [Primary](quarter_change.py) and [audit](audit_quarter_change.py), $F\ge1$. Enumerate the powers $E,F$ with $D=EF$, $M=D^2 F$, using the bounds above. For $N\le8192$ when $D>2^{14}$, or every admissible $N$ for smaller $D$, the first program uses a discriminant and the second uses integer iteration for (1). Both find nine positive roots and zero matches at both positions. They apply different preliminary filters.
* [Direct check](direct_quarter.py). Independently of the reduction, for $p^v\le4096$ and $4a<15v$ test all divisors $X_i$ of $2(p^a-1)$ by (1) of the earlier note. There are 2,274 parameter choices, 22 placements matching twice, 14 distinct start pairs and no triples. This bounded check is a control only.

**The remaining range $D>2^{14}, N>8192$.** Search over $w$ as bounded in Section 3. The audit uses binary search for equality
$$
 (Mw+h cN^3)(DN^2+2h^4)^2=h(h^7M+w)^2. \tag{7}
$$
The left side increases on its search interval. For $c=-1$ its derivative has the sign of $4DMw-7hDN^3-6h^5N$, positive since the program checks $8N^3<M$ at the upper end and $D>2^{14}$. The audit finds zero roots.

The primary program tests only the floor of $(h^{15}F/w)^{1/4}$ and the next integer. To see why, divide (7) by $MwD^2N^4$ to get
$$
 \frac{h^{15}F}{wN^4}
 =\frac{(1+hcN^3/(Mw))(1+2h^4/(DN^2))^2}{(1+w/(h^7M))^2}.
$$
The three corrections have absolute values at most $4386/D,32/D,4/D$, respectively, by Sections 2–3 and $D>2^{14}$. In this range $D\ge EN^4/2^{16}>2^{37}$, so the displayed quotient differs from 1 by less than $2^{14}/D<1/N$. Taking fourth roots preserves this error bound, which proves the two-integer test. Neither choice passes the necessary congruence in (5).

Run from the repository root with Python 3.8 or later and assertions enabled. [Recorded output](quarter_change.log).

~~~sh
for src in check_transition quarter_change audit_quarter_change direct_quarter
do
  python3 "$src.py" || exit 1
done
~~~

OpenAI ChatGPT (Codex, GPT-6) developed this proposed argument and ran the code. The implementations share the analytic bounds. Independent review is pending. No solution to the unrestricted problem is claimed.
