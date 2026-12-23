# What abc gives for #850: a solution is an abc triple of quality above 2

**Correction (23 December 2026).** The previous version of this note (commit f3a3bd9) was titled "Does abc alone settle #850? A negative result". It concluded that abc gives no finiteness and that $R(n)<n$ "is not excluded by abc". **Both statements are false.** The note applied abc only to the triples $(x+i,\,d,\,y+i)$ and missed the triple given by the Pell identity $y(y+2)+1=(y+1)^2$. With that triple, abc gives $R(n)\gg_\varepsilon n^{2-\varepsilon}$, not $n^{1-\varepsilon}$, and so finiteness. The repository already cited the classical result elsewhere (DENSITY_THEOREM.md, literature paragraph: Langevin, abc implies finitely many partners), so the two notes contradicted each other. This version replaces the earlier text.

Notation: $x<y$ with $\operatorname{rad}(x+i)=\operatorname{rad}(y+i)$ for $i=0,1,2$, $d=y-x$, and $R(n)=\operatorname{rad}(n(n+1)(n+2))$. The quality of a coprime triple $a+b=c$ is $q=\log c/\log\operatorname{rad}(abc)$. No human review; the general problem remains open.

## 1. The radical bound

**Lemma 1.** $R(y)\mid d$. In particular $R(y)\le d\le y-1$.

*Proof.* Let $p\mid y(y+1)(y+2)$, say $p\mid y+i$. Since $\operatorname{rad}(x+i)=\operatorname{rad}(y+i)$, also $p\mid x+i$, so $p\mid(y+i)-(x+i)=d$. $R(y)$ is squarefree and each of its prime factors divides $d$. ∎

This is the reduction used in PARTNER_HEIGHT_SCAN.md (credited there to Arana).

## 2. The quality-2 triple

**Proposition 2.** If $(x,y)$ is a solution of #850, then
$$a=y(y+2),\qquad b=1,\qquad c=(y+1)^2$$
is a coprime triple with $a+b=c$, $\operatorname{rad}(abc)=R(y)\le y-1$, and quality
$$q=\frac{2\log(y+1)}{\log R(y)}\ \ge\ \frac{2\log(y+1)}{\log(y-1)}\ >\ 2 .$$

*Proof.* $a+1=c$ is the identity $(y+1)^2-y(y+2)=1$, and $\gcd(a,1)=1$. We have $\operatorname{rad}(abc)=\operatorname{rad}(y(y+1)^2(y+2))=R(y)$. Lemma 1 gives the bound. ∎

The largest known quality of any abc triple is $1.6299$, for $2+3^{10}\cdot109=23^5$ (Reyssat). A solution of #850 would therefore give a triple of quality above 2, far beyond every triple known.

**Why three coordinates matter.** With only the offsets 0 and 1, Lemma 1 gives $\operatorname{rad}(y(y+1))\le d<y$. That is the triple $(y,1,y+1)$ with quality above **1**, which abc allows. Accordingly the two-term problem has the infinite family $x=2(2^r-1)$, $y=x(x+2)$, and the sporadic pair $(75,1215)$. The third offset brings in $y(y+2)+1=(y+1)^2$, where $c$ has size $y^2$ instead of $y$. This doubles the quality that a solution must reach.

## 3. Conditional consequences

**Corollary 3 (abc gives finiteness).** Suppose that for some $\kappa<2$ there is a constant $K$ with $c\le K\operatorname{rad}(abc)^{\kappa}$ for every coprime triple. Then #850 has only finitely many solutions. The abc conjecture is the case $\kappa=1+\varepsilon$.

*Proof.* Proposition 2 gives $(y+1)^2\le K(y-1)^{\kappa}$, so $y$ is bounded. Each $y$ has fewer than $y$ choices of $x$. ∎

This is the classical argument. Lebowitz-Lockard (arXiv:2507.09899) attributes it to Langevin; we have not checked Langevin's paper.

**Update.** abc with an explicit constant now has a Lean proof that passes every independent checker (Alpöge, an anonymous collaborator and Claude; released 12 December 2026). It has not yet been refereed by humans. Corollary 3 therefore holds with the explicit bound $y+1<2^{2^{2^{102}+1}}$; see [EFFECTIVE_FINITENESS.md](EFFECTIVE_FINITENESS.md). Corollary 4 remains conditional, because the proved constants are towers of 2.

**Corollary 4 (an inequality with no known exception gives none).** If $c<\operatorname{rad}(abc)^2$ for every coprime triple, then #850 has no solution. Every known triple satisfies this inequality, since none has quality above 1.63.

Shorey and Tijdeman (arXiv:1612.05438, Theorem 9.1) obtain the full negative answer from Baker's explicit form of abc. Corollary 4 needs only a much weaker explicit statement, exponent 2 with constant 1. We have not checked whether this weaker statement is stated in the literature with this application.

## 4. Numerics (evidence only)

`abc_quality.py` ([log](abc_quality.log)) computes the quality of $(n(n+2),1,(n+1)^2)$ for every $n\le10^7$. The highest values are $1.4557$ at $n=48$ ($48\cdot50+1=7^4$, $R=210$) and $1.4391$ at $n=4374=2\cdot3^7$. For $243\le n\le10^7$ the minimum of $R(n)/n$ is $22.82$, at $n=1024$, which agrees with the bound $R(n)\ge20n$ proved in PARTNER_HEIGHT_SCAN.md for $243\le n\le10^{12}$. On that range the quality is below $2\log(n+1)/\log(20n)<2$.

## 5. What remains of the earlier note, and what this means for an unconditional proof

The earlier note was right on one point: the triples $(x+i,\,d,\,y+i)$ give nothing. $d/\gcd(x+i,d)$ carries a cofactor that nothing controls, so abc applied to them is satisfied for every $d\ge R(y)$.

For an unconditional proof, Proposition 2 locates the difficulty. Excluding solutions means excluding triples $(y(y+2),1,(y+1)^2)$ of quality above 2 among those $y$ that have a partner. No unconditional method excludes quality 2 for this family. The best unconditional results (Stewart–Yu) give only $\log c\ll\operatorname{rad}(abc)^{1/3+\varepsilon}$. So any unconditional proof has to use the partner $x$ in an essential way: $R(x)=R(y)$, $R(y)\mid d$ and the matching exponent patterns. This is what the project's partial results do. The barrier notes (PELL_EXCESS_BARRIER.md, LOCAL_TRIPLE_BARRIER.md, PRIMITIVE_BARRIER.md) show that the methods used so far stop short of this.
