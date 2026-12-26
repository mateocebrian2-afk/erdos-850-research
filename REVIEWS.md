# Reviews of proposed arguments

Each entry records what a reviewer checked, how, and what was found. A review by an AI model is not independent human review.

## CENTER_DESCENT, ENDPOINT_SUPPORT and EXTREME_POSITIONS (section 1), 26 December 2026

Reviewer: Claude (Anthropic, Claude Opus 5.5). The notes were written by OpenAI Codex (GPT-6).

**Verdict.** No error affecting a stated result. One arithmetic slip in ENDPOINT_SUPPORT, now corrected; the conclusion was unaffected.

**[CENTER_DESCENT.md](CENTER_DESCENT.md).** Checked line by line:

* $c=N^3/M$ is an integer with $1<c<A$. The case $c=1$ is excluded mod 3.
* $b^3\mid g$, and $h=g^4/c^3=N^3/(Mb^4)$.
* The endpoint reductions give integrality of $k$ and $e$, with the factor 2 for $\gcd(N-1,N+1)$.
* Catalan–Mihăilescu excludes $k=e=2$. $e=1$ gives an integral point of $Y^2=X^3+4$ with $X>0$; LMFDB 108.a2 lists only $(0,\pm2)$.
* The lower height bound uses $a\le A/c^{3/4}$.
* I checked the identities for $d$, $e=2b^3+ad$ and $Ek=(L+2b)^3$ independently with SymPy.
* The bound $E<259/300+8/L$ uses $g^{1/3}>(15/2)^2$, which follows from $g^{1/6}>15/2$. The note's text quotes the weaker $g^{1/3}>56$.
* I recomputed the finite check independently: 5,064 tuples, no solution. The steps to $L>(7/10)\sqrt g$ and the upper height bound follow.
* The identity $d\sqrt h/2=Jz-1/z$ was checked symbolically. The two exclusions hold with the stated margins (for example $-0.49942$ and $0.49976$ at $61/100$ and $41/25$). The lower bounds for $b$ follow from $h<4/q$ and $h<4q$.
* The verifier reproduces its log exactly.

**[ENDPOINT_SUPPORT.md](ENDPOINT_SUPPORT.md).** Checked:

* The identity for $D-4$.
* $p\mid D-4$ for every odd prime of the endpoint quotients, since $\nu_p(e)\ge3\min(r,s)-r>0$ and $N^5/M^3\equiv1\pmod p$.
* The exclusion of $D=4$. At odd primes other than 5 the two terms have valuations $r$ and $2r$. At 2 they have valuations $r+2$ and $2r+2$; the note had $2r+1$, from writing $\nu_2(e)=2r-1$ instead of $2r$. Both values exceed $r+2$, so $D\ne4$ either way.
* The separation $N^2<V<U<N^5$, $0<U/V-1<2/(N-1)$, and $\gcd(U,V)\mid4$.
* The Matveev application with degree one, $B=10X$ and $X<2^{100}$.
* The lattice argument. This covers the norm bound (2), the Gram–Schmidt lower bound from leading minors, the reduction of the bound on $X$, the exact enumeration of the ellipsoid, the proximity and size filters, and the cubic in $M$ with its bisection.
* With python-flint 0.9.0 the primary run (18 s) and the audit (20 s) reproduce both logs exactly. That gives $R>100000$ and the exclusion $1/25001\le q\le25001$.

**[EXTREME_POSITIONS.md](EXTREME_POSITIONS.md), sections 1–3.** Checked:

* The certificate criterion: the height bound $t\le\ell+d+1/1000$, the valuation of $G(N,M)$ from the order inequalities, the loss at 2 of at most $\min(n,m)$, the lower bound for $|G(N,M)|$, the convexity of the interval test, and the final resultant step.
* The deductions in section 2 for the case used by ENDPOINT_SUPPORT. In the concentrated case the rows for H force a fall beyond five at that position, which rules out one endpoint lacking a rise beyond three when no fall exceeds three.
* The verifier checks coverage from $t=1$ through $\ell+d+1/1000$. The primary run (32 s) and the cross-check (26 s) reproduce their logs exactly.

**Not checked.** The smaller-start exclusion through 140 million, which all three notes cite. The certificate searches themselves; only their outputs were verified. The other sections and notes in this line.
