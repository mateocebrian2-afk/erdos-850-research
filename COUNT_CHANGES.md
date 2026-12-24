# Counting matches by the product of changing primes

24 December 2026 · Erdős #850 · Supplement for review

Use $X_i=x+i$, $Y_i=y+i$, $R_i=Y_i/X_i$, $D=y-x$ for a match with $1\le x<y$. Let $E_i$ be the primes with nonzero exponent change at offset $i$, $S=\bigcup E_i$, $P=\prod_{p\in S}p$. Let $N_F(B)$ count pairs $(x,y)$ with $P\le B$ and $|S|\le F$, without bounding either start.

For $B\ge 30$ and integers $F\ge3$ we obtain, with an absolute implied constant,
$$
 N_F(B)\le B^{1/3}\exp\big(O(F^2\log\log B)\big).
$$
In particular this is $B^{1/3+o(1)}$ whenever $F=o(\sqrt{\log B/\log\log B})$. The argument uses the classical logarithmic-form bound of [CHANGING_PRIMES.md](CHANGING_PRIMES.md) and support equality. It is separate from the proposed global finiteness argument and the [three-prime computation](THREE_CHANGES.md).

### A uniform height bound

Write $f=|S|$, $H=\log(y+2)$ and $L=\log(x+2)$. The two comparisons in the linked note apply to $r=R_1/R_0$ since $0<1-r<6/(x+2)$ and $0<r X_1/X_0-1\le6/(y+2)$. Using [Matveev's estimate in degree one, Luca and Oyono, Theorem 2](https://math.colgate.edu/~integers/n33/n33.pdf#page=3), we may take
$$
 C=1.4\cdot30^4(f+1)^{4.5}(30\log B)^f,\qquad T=C(1+\log(3H)).
$$
Indeed $r$ uses at most $f$ primes at most $B$, and its exponents have absolute values at most $2H/\log 2<3H$. In the second comparison the extra factor has logarithmic height at most $L$. Hence $L<\log6+T$, $H<\log6+LT$, and $H<4T^2$. For $z=\sqrt H>1$ this gives $z<6C\log(ez)$, so $z<12C\log(12eC)$ by monotonicity of $z/\log(ez)$.

We can replace $f$ in $C$ by $F$. Thus an integer $A=\lceil(12C\log(12eC))^2/\log 2\rceil$ bounds every absolute exponent change and $H/\log 2$, with $\log A=O(F\log\log B)$.

### Recovering the possible primes from one ratio

Set $P_i=\prod_{p\in E_i}p$. An odd prime occurs at only one offset, and 2 at most twice. Hence $P_0P_1P_2\le2P$. Take an index with $P_i\le(2B)^{1/3}$. Its index and the integer $P_i$ cost at most $3(2B)^{1/3}$ choices. Factoring $P_i$ determines $E_i$, so at most $(2A+1)^F$ signed exponent choices determine $R_i=u/v$ in lowest terms.

Now every **odd** prime $p\in S\setminus E_i$ divides $D$ and cannot divide $X_i$ because it occurs at a different offset. From $X_i(u-v)=vD$ we get $p\mid u-v$. Consequently
$$
 S\subseteq E_i\cup\{2\}\cup\{p:p\mid u-v\}.
$$
Since $1\le u-v\le y+2$, this list has size at most $F+1+A$. The number of ways to select at most $F$ primes is at most $(F+2+A)^F$, by allowing a blank in each slot. To specify a second ratio at a fixed other offset $j$, at most $(2A+1)^F$ further choices suffice. Finally,
$$
 X_i=\frac{(j-i)(R_j-1)}{R_i-R_j},\qquad
 x=X_i-i,\qquad y=x+X_i(R_i-1).
$$
The denominator is nonzero since $D>0$ and $i\ne j$. Thus each valid description determines one pair. Multiplication gives the asserted bound.

This counts descriptions. It gives no running time for finding the prime divisors of $u-v$, no practical bound on the starts, and no exclusion of any particular pair. The argument and text were developed with OpenAI ChatGPT (Codex, GPT-6) and await independent review.
