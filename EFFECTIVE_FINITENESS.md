# Effective finiteness for Erdős #850 from the Lean-checked explicit abc inequality

23 December 2026 · Erdős problem #850 · Consequence of a published theorem, with a Lean bridge

**Theorem.** Let $x<y$ be positive integers such that every prime factor of $y+i$ divides $x+i$ for $i=0,1,2$. In particular this holds for every #850 pair. Then
$$
y+1\;<\;T:=2^{2^{2^{102}+1}} .
$$
Hence #850 has only finitely many solutions, and the question is equivalent to a search below $T$.

This rests on one external input: the explicit abc inequality `AbcInequalityRationals` of Alpöge, an anonymous collaborator and Claude. Its Lean proof has passed every independent checker (Section 3). It has not yet been read by human referees. The question whether **any** solution exists is still open. The bound is far beyond any computation.

## 1. The input

The statement `AbcInequalityRationals.Statement`, published by L. Alpöge on 7 December 2026, says the following (copied from `statements/AbcInequalityRationals.lean` in [AndrewVSutherland/alpoge-anon-claude](https://github.com/AndrewVSutherland/alpoge-anon-claude), commit `d4095ec`, sha256 `3272d992…e8f1af`). For every integer $n\ge0$ and all coprime positive integers $a,b$ with $a+b=c$,
$$
c\;\le\;\operatorname{tow}_3(12n+90)\cdot\operatorname{rad}(abc)^{1+\frac1{n+1}},
$$
where $\operatorname{tow}_0(t)=t$ and $\operatorname{tow}_{h+1}(t)=2^{\operatorname{tow}_h(t)}$. The radical is `naturalRadical m = ∏ p ∈ m.primeFactors, p`. This is the classical abc inequality with an explicit constant. We read the Lean text ourselves: the exponent `1 / (n + 1)` is real division, because the expected type is `ℝ`.

## 2. Proof of the theorem

**Step 1.** $\operatorname{rad}(y(y+1)(y+2))\mid y-x$. Let $p$ be a prime with $p\mid y+i$. By hypothesis $p\mid x+i$, so $p\mid(y+i)-(x+i)=y-x$. The radical is the product of these distinct primes. Since $y-x\ge1$, we get $R:=\operatorname{rad}(y(y+1)(y+2))\le y-x<y+1$.

**Step 2.** Take $a=y(y+2)$, $b=1$, $c=a+b=(y+1)^2$. They are coprime, and $\operatorname{rad}(abc)=R$. Apply the input with $n=1$, that is $\varepsilon=\frac12$ and constant $K=\operatorname{tow}_3(102)=2^{2^{2^{102}}}$:
$$
(y+1)^2\le K\,R^{3/2}<K\,(y+1)^{3/2}.
$$
Hence $(y+1)^{1/2}<K$ and $y+1<K^2=2^{2^{2^{102}+1}}$. ∎

**The choice $n=1$ is optimal here.** With $n=0$ the exponent is $2$, and $(y+1)^2\le K R^2$ holds trivially for this triple, since $R<y+1$. With $n\ge2$, $(y+1)^{n/(n+1)}<\operatorname{tow}_3(12n+90)$ is a larger bound.

**Why three coordinates matter.** With only the offsets $0,1$ Step 1 gives the triple $(y,1,y+1)$ of quality above 1, which abc allows. Accordingly the two-term problem has the infinite family $x=2(2^r-1)$, $y=x(x+2)$. The third offset brings in $y(y+2)+1=(y+1)^2$, where $c$ has size $y^2$. The triple then has quality above 2. See [ABC_CONDITIONAL_ANALYSIS.md](ABC_CONDITIONAL_ANALYSIS.md).

## 3. Status of the input

* The 41 statements were published on 7 December 2026 (`alpo.ge/statements_only.tar.gz`). The proofs were released on 12 December. `AbcInequalityRationals` is proved in project 11 (`11-abc-roth-subspace-class-groups`).
* A. V. Sutherland's [verification page](https://math.mit.edu/~drew/alpoge-anon-claude/) reports that all 448 checks of the 59 target theorems pass. The checkers are Lean's default and paranoid kernels, nanoda, con-leche, con-ron, `lake comparator`, and whole-closure replays by Lean's kernel and lean4lean. The proofs use only the three standard axioms. The page also says that whether the statements say what is intended is a separate question it does not settle. For this statement we have read the Lean text ourselves (Section 1): it is the classical inequality.
* OpenAI's preprint *The abc conjecture* (11 December 2026, [openai/math](https://github.com/openai/math)) gives an independent proof. A [report](https://redreamality.com/blog/abc-conjecture-openai-preprint-lean-check/) of Sutherland's check says its explicit form passes every check: $c\le\max\{\operatorname{tow}_6(10^{15}N),\operatorname{rad}(abc)^{1+\varepsilon}\}$ with $N=1+\lceil1/\varepsilon\rceil$. We have not read that Lean statement. Taking it as reported, $\varepsilon=\frac12$ gives $(y+1)^2\le\operatorname{tow}_6(3\cdot10^{15})$, a much weaker bound than ours.
* Neither proof has been refereed by humans as of this note. The theorem above is therefore unconditional only modulo the correctness of a machine-checked proof that no one has yet read.

## 4. Lean bridge

[lean/Erdos850AbcBridge.lean](lean/Erdos850AbcBridge.lean) proves the following, taking `AbcInequalityRationals.Statement` as a hypothesis:
* `lt_bound_of_abc`: the theorem above, with $T$ written as `tower 3 102 ^ 2`;
* `tower_sq_eq`: `tower 3 102 ^ 2 = 2 ^ 2 ^ (2 ^ 102 + 1)`;
* `erdos_850_pairs_finite`: the set of #850 pairs is finite;
* `erdos_850_iff_bounded`: the Formal Conjectures statement `Erdos850.erdos_850` (commit `9212377`) holds if and only if a pair exists below $T$.

The file follows the conventions of the bridges in `further/formal-conjectures/` of Sutherland's repository. It contains copies of the two statements, and it imports only Mathlib, at the commit the proofs use (`d13f23b`, Lean v4.34.1). It compiles with no `sorry`, and `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` ([log](lean/Erdos850AbcBridge.log)). [lean/README.md](lean/README.md) says how it was compiled and how to rerun it. A bridge relates statements. It is not a check of any proof of its hypothesis.

## 5. What this changes in this repository

1. **#850 is effectively finite.** Every pair satisfies $x<y<T$. Existence is still open. Erdős's question ("can there exist…?") is not answered by this note.
2. **The density theorems are superseded as asymptotic statements.** The number $N(X)$ of starts with a partner is bounded. [DENSITY_THEOREM.md](DENSITY_THEOREM.md) keeps one feature: it uses only classical results and does not depend on the new proofs.
3. **The nonexistence results are untouched.** Finiteness says nothing about small solutions. The search bounds ($x>1.4\cdot10^8$ and $y>2\cdot10^{12}$) and the exclusions of special branches are still the only statements of nonexistence in the project.
4. **What would finish the problem.** Suppose that for some $\varepsilon<1$ the inequality $c\le K\operatorname{rad}(abc)^{1+\varepsilon}$ held for all coprime triples with $K\le(2\cdot10^{12})^{1-\varepsilon}$. For $\varepsilon=\frac12$ this means $K\le1.4\cdot10^{6}$. Step 2 would then give $(y+1)^{1-\varepsilon}<K\le(2\cdot10^{12})^{1-\varepsilon}$. This contradicts $y>2\cdot10^{12}$ ([PARTNER_HEIGHT_SCAN.md](PARTNER_HEIGHT_SCAN.md) to $10^{12}$, extended to $2\cdot10^{12}$ in the eighteenth result of [RESEARCH.md](RESEARCH.md)), so there would be no solution. Baker's explicit form of abc gives such a constant; this is the route of Shorey and Tijdeman (arXiv:1612.05438, Theorem 9.1). The proved constants are towers, so the gap is astronomical. It is not a gap that computation can close.
5. **Comparison with the Hexagon preprint.** [2612.05329v1](https://hexagonmath.org/pdf/2612.05329v1) (21 December 2026) claims the much smaller threshold $\log y<2^{31\,403\,743}$. It uses a "fixed-parameter length comparison" taken from project 11 and stated there without proof (see [SIX_BLOCKS.md](SIX_BLOCKS.md)). Our bound is weaker. Its only input is the published statement.

## 6. Priority and credits

The implication "abc ⟹ finitely many #850 pairs" is classical; Lebowitz-Lockard (arXiv:2507.09899) attributes it to Langevin. The finiteness consequence of the new abc proofs has been noted before: M. V. Prizmic's [Zenodo list](https://zenodo.org/communities/prizmic-mathematics/records) of Erdős problems whose conditional resolutions become unconditional includes "850 (partial)", and the Erdős Problem a Day [working report](https://erdosproblemaday.com/report/850) notes that abc leaves at most finitely many solutions. What this note adds is the explicit bound from the published constant, the one-sided version, and the Lean bridge. The abc theorem is due to Alpöge, an anonymous collaborator and Claude, and independently to OpenAI. Sutherland's verification and readable edition made it possible to read the exact statement.
