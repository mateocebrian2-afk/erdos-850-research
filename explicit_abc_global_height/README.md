# Explicit abc: a global finite-height reduction and a direct bound for both endpoint branches

This note first audits [PR 261](../right_single_a1_weighted_subspace/README.md), then records a separate consequence of the newly released explicit rational abc inequality. The external abc input is identified precisely; we do **not** claim to prove abc, to enumerate its immense exceptional range, or to solve Erdős #850.

## 1. Audit of the classical a=1 proof

The weighted Bugeaud–Laurent estimate was rechecked against [Theorem 3 and Corollary 1, manuscript page 4](https://irma.math.unistra.fr/~bugeaud/travaux/logpadicdef.pdf#page=4). The factors of the constant, the degree/residue-degree 1, the positive heights, and the 2-adic unit assumptions give the stated bound. Matveev's [Theorem 2.1, p.1219](https://www.mathnet.ru/links/5646f8921f46364ead641a660a874d86/im314_eng.pdf#page=3) explicitly uses the weighted parameter of (1.3) when the logarithms are Z-linearly independent and the final coefficient is nonzero; these conditions hold by prime factorization and odd d/even f. The normalized primitive fraction and the product at infinity, 2 and 3 satisfy Schlickewei's theorem as stated in [Bilu, Theorem 2.3](https://numdam.org/item/AST_2008__317__1_0.pdf#page=5), including for rational alpha. A line through the origin contains at most one primitive positive pair. No error was found in the argument on the reduced endpoint assumptions. This is a separate internal mathematical recheck, not human peer review or a new proof of the earlier chart reductions.

The original proof remains useful independently of the recent effective results. The following alternative removes its non-effectivity, and also the unbounded a>1 regime, using an explicit external theorem.

## 2. Precisely identified new input

Take the statement [AbcInequalityRationals.Statement](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/statements/AbcInequalityRationals.lean) (Alpöge, anonymous collaborator, Claude; December 2026). Its natural radical is the product over the finite set of prime divisors. Its literal statement is:
\[
 a,b>0,\quad \gcd(a,b)=1,\quad a+b=c
 \ \Longrightarrow\ c\le K_n\operatorname{rad}(abc)^{1+1/(n+1)},
 \quad K_n=\operatorname{tower}(3,12n+90),
\]
where \(\operatorname{tower}(0,t)=t\) and \(\operatorname{tower}(h+1,t)=2^{\operatorname{tower}(h,t)}\).

This is not merely the placeholder theorem in the statement file. Andrew V. Sutherland's [independent verification, result row 2](https://math.mit.edu/~drew/alpoge-anon-claude/index.html) reports acceptance of its proof in several separate kernels with only the three standard axioms. The [second independent checking run for the shorter Sernau development, row AbcInequalityRationals](https://math.mit.edu/~drew/abc-lean/bridges/index.html) additionally reports a verified bridge from `abc_explicit` to the exact same published statement. The provenance and verification boundary are important: this is a very recent formally verified input reported by others, not a local re-build of that enormous external development or a claim of completed conventional mathematical refereeing.

We use only this elementary natural-integer statement, not an interpretation of the more complicated geometric definitions, and leave the external abc inequality as an explicit hypothesis in our own Lean file.

## 3. Global consequence for Erdős #850 (every support rank)

Let positive integers \(x<y\) have exactly the same prime divisors term by term at shifts \(0,1,2\). Put \(N=y+1\) and \(D=y-x\). Every prime of \(y(y+1)(y+2)\) divides \(D\) by subtracting the matched term. Their product, being squarefree, divides \(D\). In fact one-sided inclusion, primes of each larger term belonging to the smaller corresponding term, suffices.

The primitive identity
\[
 1+y(y+2)=(y+1)^2=N^2
\]
is the one used by Shorey–Tijdeman in [Theorem 9.1](https://arxiv.org/pdf/1612.05438#page=13). Its radical is \(\operatorname{rad}(y(y+1)(y+2))\le D<N\). Apply the precise new rational abc inequality with \(n=1\), i.e. epsilon \(1/2\) and \(K=K_1=\operatorname{tower}(3,102)\):
\[
 N^2\le K D^{3/2}<K N^{3/2},\qquad
 \boxed{N<K^2.}
\]
Equivalently, the integer-only calculation is \(N^4\le K^2 D^3<K^2 N^3\), hence \(N<K^2\). A hypothetical counterexample therefore lies in the single explicit finite domain \(1\le x<y<K_1^2\), for **every** support rank. This is the classical eventual-finiteness consequence of abc specialized to a specific externally verified effective constant; it is not a new unconditional proof of the Shorey–Tijdeman implication, nor a tractable enumeration.

The bound is astronomically large. The stronger recent [three-term height threshold preprint](https://hexagonmath.org/pdf/2612.05329v1) reports \(\log N<2^{31403743}\) using a distinct length-comparison input and a polynomial in Witt coordinates. Our much weaker numerical bound is deliberately independent of that input. In particular it must not be described as the best numerical global cutoff. It supplies a short transparent formal bridge from the precise rational abc statement.

**Do not conflate** the new inequality with Baker's stronger pointwise inequality used by Shorey–Tijdeman. Baker's conclusion \(c<\operatorname{rad}(abc)^{7/4}\) with no multiplier would exclude every hypothetical pair immediately. A bound with a huge multiplier cannot be substituted to obtain that conclusion.

## 4. Direct size bound for all reduced endpoints, even without the center equations

Return to PR 243--261:
\[
 3^c C^d+1=2^v r^a,\qquad r-1=2^u3^e C^f.
\]
Let \(a,c,d,e,u,v\) be positive integers, \(r,C\) distinct primes outside \(\{2,3\}\), and \(f\ge2\). The endpoint inequalities suffice, without any restriction on \(d/f\), \(N\), center exponents, the c/e gap, or whether C divides an order. Write \(R=\log r,\ L=\log C,\ H=\log(2^v r^a)\), so \(2L<R\).

Use abc at \(n=3\), epsilon \(1/4\), \(K'=K_3=\operatorname{tower}(3,126)\). Set \(k=\log K'+(5/4)\log 6\). The first equation has primitive terms; its radical is \(6Cr\). Consequently
\[
 H\le k+(5/4)(L+R)<k+(15/8)R. \tag{1}
\]
If \(a\ge2\) then \(2R\le H\), giving immediately \(R<8k\), \(H<16k\).

If \(a=1\), put \(T=2^v\), \(A_0=T(r-1)=2^{u+v}3^e C^f\), \(B_0=Tr-1=3^c C^d\), \(G=\gcd(A_0,B_0)=3^{\min(c,e)}C^{\min(d,f)}\). Then \(A_0+(T-1)=B_0\) and the normalized positive terms \(A=A_0/G,\ W=(T-1)/G,\ B=B_0/G\) satisfy \(A+W=B\), \(\gcd(A,W)=1\). All primes of \(AB\) belong to \(\{2,3,C\}\), so \(\operatorname{rad}(AWB)\le 6 C W\). Moreover \(B/W=(Tr-1)/(T-1)>r\). The same abc inequality gives
\[
 rW<B\le K'(6 C W)^{5/4},
 \qquad R<k+(5/4)L+\tfrac14\log W
 <k+(5/4)L+\tfrac14(H-R). \tag{2}
\]
Using \(2L<R\), (2) implies \(5R/2<4k+H\); substitute (1) to obtain \(5R/8<5k\), i.e. \(R<8k\). Then \(H<16k\). In particular all \(a\ge1\) satisfy
\[
 \boxed{2^v r^a < \exp(16k)=6^{20}K_3^{16}.}
\]
This is an effective finite cutoff for the entire endpoint chart, with no Matveev, Yu, Bugeaud–Laurent or Subspace-theorem hypothesis beyond the explicit abc input. The uniform numerical bound is worse than useful old low-height cutoffs, but addresses the formerly unbounded parameter regimes simultaneously. It does not show that the finite exceptional set is empty.

## 5. Formal verification scope

`Bounds.lean` checks the support-divides-gap argument with Mathlib's radical, the global cutoff for the squared natural abc inequality at epsilon 1/2, and the elementary normalized ratio and linear endpoint bounds. The endpoint instantiation of abc and logarithms is spelled out above. We do not import the 2026 external proof tree into this repository; the global theorem takes its squared abc premise explicitly, which follows by squaring the positive real inequality in section 2. All six theorem axiom reports are checked by CI. No enumeration of the global bound, no Baker bound without a multiplier, and no global nonexistence conclusion is claimed.

Next: exploit the shape of the exceptional abc triples or a substantially sharper bound on this restricted family \(1+y(y+2)=(y+1)^2\); a brute-force scan to the displayed cutoff is infeasible.

**CI:** [run 53314083955](https://github.com/mateocebrian2-afk/erdos-850-research/actions/runs/53314083955) passed on Lean 4.36.0: all six named downstream theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`. The external abc bound is an explicit theorem hypothesis, not a local imported dependency.
