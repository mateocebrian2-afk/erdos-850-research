# Can every false candidate be rejected with at most one internal prime?

22 December 2026 · Erdős #850 · Research note for review

For the **16 fixed candidates** from [the previous comparison and worked example](MIXED_CHARACTERS.md), the answer is yes. More precisely, **each of the 62 missing prime occurrences works on its own**, with a suitable external factor. This is unconditional. The [checker](one_internal.py) also determines the ten additional thresholds in the divisibility variant. See the [complete list](one_internal.log).

For arbitrary starts we give a conditional classification using **three terms in Skolem's conjecture**, and an unconditional result for restricted supports using a theorem of Bérczes, Hajdu and Tijdeman. These have different scopes. Neither establishes the general assertion or resolves #850. No priority claim or external review.

## 1. Which candidates and which moduli?

Fix $x\ge1$, let $S_i$ be the prime divisors of $x+i$ for $i=0,1,2$ and let $P=\bigcup_i S_i$. Fix squarefree $F_i$ supported in $S_i$. Write $sf$ for the squarefree part obtained from exponent parities. Set lower bounds $L_{ip}=1$ for $p\in S_i$, or $L_{ip}=v_p(x+i)$ for the divisibility variant.

At modulus $m$ ask for positive products $Y_i$ with exactly those prime sets, $sf(Y_i)=F_i$, $v_p(Y_i)\ge L_{ip}$ on $S_i$, and $Y_i\equiv y+i\pmod m$ for one common residue. A **false** candidate has no positive consecutive triple with those constraints. In particular a pattern realized at the anchor is not false merely because we seek a larger partner.

A **subset witness** is a positive start $t$ with $sf(t+i)=F_i$ and supports contained in $S_i$. Put $e_{ip}=v_p(t+i)$. For every deficiency $e_{ip}<L_{ip}$ mark the prime power

$$p^{e_{ip}+1}.$$

In the ordinary problem these are just the missing primes.

**Claim under study.** Write $B$ for any positive integer supported on $P$ (possibly 1). The following are equivalent under the hypothesis in Section 3, and unconditionally in the 16 checked cases.

1. For every $m$ coprime to all primes of $P$, the test at $Bm$ passes.
2. There is a subset witness and none of its marked powers divides $B$.

Equivalently, if there is no witness an external modulus suffices. With a witness, each marked power separately suffices together with some external modulus. An external factor can always be enlarged since rejection persists under taking multiples.

### The easy direction is unconditional

Starting with $t+i$, raise each deficient exponent by a sufficiently large even multiple of $\varphi(Bm/p^{v_p(B)})$, using $\varphi(1)=1$. This preserves the residue away from $p$. At $p$ both old and new products are zero modulo $p^{v_p(B)}$ whenever that exponent is positive, since $v_p(B)\le e_{ip}$. Other factors do not affect that vanishing. This proves 2 implies 1, even for arbitrarily large powers of unmarked primes.

## 2. Uniqueness without any support information

The ordered triple of squarefree parts alone determines **at most one** positive start. This is a corollary of [Bennett, Theorem 2.2](https://personal.math.ubc.ca/~bennett/paper21.pdf), used earlier for the [quartic enumeration](QUARTIC_SQUAREFREE_BOUND.md).

Indeed put $b=F_1$ and $d=F_0F_2/\gcd(F_0,F_2)^2$. A realization has $t+1=bu^2$ and $t(t+2)=dv^2$, hence

$$b^2u^4-dv^2=1.$$

Here $d>1$ because $(t+1)^2-1$ lies strictly between consecutive squares. The theorem gives at most one positive solution except at $(b,d)=(1,1785)$. There the possible starts are $168$ and $57120$. The right squarefree parts are $170$ and $2$ respectively, since $57122=2\cdot169^2$. They cannot realize the same ordered triple.

Thus any proper subset witness already proves falsity in the ordinary problem. This argument alone gives no rejecting modulus. Uniqueness is what allows us to speak of **the** missing primes.

## 3. A conditional reduction to three terms over the rationals

Let $U$ be the positive rational numbers with numerator and denominator supported on $P$. The only conjectural input we use here is the following special case of [Skolem's conjecture as stated by Harari and Voloch, Remark 2.5](https://www.imo.universite-paris-saclay.fr/~david.harari/articles/dhvol.pdf).

> For $a,b\in U$ and a positive even integer $n$, if $bV-aW=1$ is solvable modulo every external $m$ with $V,W\in U^n$, it is solvable in the rationals with $V,W\in U^n$.

Denominators are units at every external modulus. For the homogeneous form use coefficients $(b,-a,-1)$ and group $\Gamma=U^n$, then divide by the third group element. The restriction to the subgroup of powers is essential to this deduction. Merely knowing that some unrestricted unit equation has a solution would give no control over the exponents.

**Proof of 1 implies 2 under this input.** By [finiteness of the S-unit equation](https://www.math.brown.edu/dabramov/MA/s1516/254/MA254-Siegel.pdf), the pairs $A,C\in U$ with $C-A=1$ form a finite set. Let $H$ bound the absolute values of all their prime valuations. Choose any even $n>2H$ divisible by $\varphi(B)$.

For each external $m$, record the residue vectors of all exponents of products passing at $Bm$, modulo $n$. There are finitely many vectors. One vector works for every external $m$. Otherwise choose a failing modulus for each vector and take their lcm, contradicting 1. Let $a_i$ be the products using the selected exponents reduced to $[0,n-1]$, zero off $S_i$.

For each adjacent pair the equation

$$a_{i+1}V-a_iW=1,\qquad V,W\in U^n$$

passes every external modulus. Apply the conjectural input separately to the two equations. The two middle rational numbers have identical valuations modulo $n$. Their valuations are bounded by $H$, so they coincide at each prime, and positivity gives equality. We now have a single rational triple $t,t+1,t+2$.

At primes outside $S_i$ the valuation is zero modulo $n$ and hence zero. A negative valuation would persist after adding or subtracting 1, impossible because adjacent supports are disjoint. Thus all three numbers are positive integers. Since $n$ is even, their squarefree parts are the required ones.

Finally let $p^k\mid B$, $p\in S_i$, and choose an adjacent index $j$. Products passing at $B$ with our selected vector satisfy $Y_j\equiv t+j\pmod{p^k}$ because the bases are units there and $\varphi(p^k)\mid n$. The common-start condition then forces $Y_i\equiv t+i\pmod{p^k}$. If $k>e_{ip}$ and $L_{ip}>e_{ip}$ this is impossible, by comparing valuations. This completes the conditional proof.

In particular, failure of the proposed classification when 1 holds and 2 fails would yield a three-term Skolem counterexample for **every** sufficiently large even multiple of $\varphi(B)$, with coefficients allowed to depend on that multiple. The reduction does not require guessing a uniform bound on the external primes.

## 4. An unconditional family for the existence of some rejecting modulus

Here several internal primes or higher powers may be needed. [Bérczes, Hajdu and Tijdeman, Theorem 2.1](https://arxiv.org/pdf/2105.00415) gives a modulus enforcing exact equality for a fixed base to a variable power minus a fixed coefficient times a product of variable powers, with difference $\pm1$. Include 3 in the modulus if needed to select the sign.

* If any $S_i$ is a singleton, apply the theorem to that coordinate and a neighbor. If a support is empty then $x=1$ and the first product is already fixed.
* Suppose $x$ is even. The middle product is odd and $Y_1\equiv F_1\bmod4$. Modulo 4 one endpoint must have valuation exactly one at 2. It is the right endpoint for $F_1\equiv1\bmod4$ and the left for $F_1\equiv3\bmod4$. If this endpoint has exactly one odd support prime, its half is a prime power. The other half is a product of powers, allowing exponent zero at 2. Their difference is 1 modulo $m$ when the original test uses $2m$. Apply the theorem to the halves, including 4 in the original modulus. This covers both middle classes when both endpoints have just one odd prime each, regardless of the middle support.

To finish, the exact pair can take only finitely many values by S-unit finiteness. For each value the remaining target $N$ is fixed. For $N>0$ include $p^{v_p(N)+1}$ for every prime in the remaining support. This fixes every exponent and hence that product. Include a further modulus larger than the absolute difference from $N$ to enforce equality. For $N=0$ an external prime excludes the residue zero. Take the lcm over the finite possibilities. The same completion argument works successively from a fixed first coordinate. Thus in these families one modulus forces an actual triple, even before imposing any extra parity or lower-bound restrictions.

## 5. Unconditional certificates for all 62 choices

Run `python3 one_internal.py` from the repository root with assertions enabled. It imports the fixed [16 rows and elementary verifier](mixed_certificates.py). The first 15 are the earlier comparison survivors, the last is the separate example. The selected sample is not a random survey. The test does not extend the 22-million interval.

First the script verifies a short certificate for each row, replacing the five earlier two-internal-prime certificates. For instance at $x=20002925$, $t=5$, the old test used internal 7 and 19963 with external 19. The new one uses internal 19963 with external 13 and 19. The 7 is present at $t+2$ and is unnecessary for ordinary support.

The rest of the script proves a stronger assertion. For **each** missing prime, it constructs an external modulus that makes this prime alone sufficient. Its external factors are the primes up to 331 outside $P$ together with the extra rows for that choice, if any. At $x=20097027$ include the preliminary rows for either extra choice. Unused external primes may be included harmlessly.

### Forcing exponents with small external primes

Write $\Delta_{ip}=v_p(Y_i)-e_{ip}$, always even. For each $r\in\{2,3,5,7,11,13\}$ and coordinate $i$ keep a bit set of all vectors $(\Delta_{ip}/2\bmod r)_{p\in S_i}$. Start with every vector.

At an external prime $q$ we only consider starts $1\le a\le q-3$, since all three products must be units. Each $(a+i)/(t+i)$ must be a square. For $2r\mid q-1$, a vector $z$ must satisfy

$$
\prod_{p\in S_i}p^{z_p(q-1)/r}
\equiv \left(\frac{a+i}{t+i}\right)^{(q-1)/(2r)}
\pmod q.
$$

For each $q$ discard starts without a surviving vector at any required position or order. Intersect each bit set with the union of its possibilities for the remaining starts. Repeat until unchanged. Every genuine solution survives each deletion step. No converse about this relaxation is needed.

In all 16 cases only the zero vectors remain. Hence every $\Delta_{ip}$ is divisible by $M=2\cdot2\cdot3\cdot5\cdot7\cdot11\cdot13=60060$. This is an exponent modulus, distinct from the test modulus.

For missing $p\in S_j$, testing at $p$ forces $Y_i\equiv i-j\bmod p$ for $i\ne j$. If at one of these coordinates

$$
(t+i)^k\not\equiv(i-j)^k\pmod p,\qquad
k=(p-1)/\gcd(p-1,M),
$$

we have a contradiction since $p-1\mid Mk$. This settles 47 choices.

### Extending the exponent modulus for the other 15 choices

Suppose all three exponent vectors are fixed modulo $M$. Choose a prime $r$ and external primes $q=hr+1$ with $h\mid M$ and $r\nmid M/h$. Then each $Y_i/(t+i)$ is an $r$-th root of unity modulo $q$. Each stored row gives a nontrivial $r$-th root $b$. The checker proves primality by trial division and enumerates $a=tb^u$ for $0\le u<r$. It verifies that the only start with

$$(a+1)^r=(t+1)^r,\quad (a+2)^r=(t+2)^r\pmod q$$

is $t\bmod q$. The byte array in `unique_start` only skips impossible second coordinates. It contains every residue of $(t+1)b^u$ reduced modulo $q$ and then modulo the array length. A collision triggers exact testing.

For the coordinate being strengthened the row supplies $c_p$ with $p^h=b^{c_p}\bmod q$, checked by powering. Since $Y_i/(t+i)=1\bmod q$, writing $w_p=\Delta_{ip}/M$ gives

$$
(M/h)\sum_{p\in S_i}c_p w_p=0\pmod r.
$$

Full column rank of the rows modulo $r$ forces every $w_p=0\bmod r$. Use $Mr$ in the preceding contradiction at this coordinate. The preliminary lift at $x=20097027$ increases $M$ by a factor of three for **all** coordinates before applying the individual lifts. Other final lifts are independent of each other.

For example, $x=20070968$, $t=8$, $p=6690323$ uses $r=3345161$ and external primes 33485061611 and 20091036967. The two rows on the left coordinate are $(1,1104108)$ and $(1,1212169)$, with determinant $108061\ne0\bmod r$. The [script](one_internal.py) contains all 35 rows. A separate direct enumeration without the byte sieve checked all 10,474,371 starts across those rows, counting the known start once per row.

### Higher powers in the divisibility variant

There are ten further occurrences with $0<e_{ip}<v_p(x+i)$. For each one the script checks that every prime in a neighboring support raised to 60060 is 1 modulo $p^{e_{ip}+1}$. Thus the neighboring product and hence the common start are fixed there, contradicting the higher required valuation. The easy direction proves sharpness when using this prime alone with external factors.

For example at $x=20020608$, $t=48$, the left coordinate has 2-adic valuation 4 instead of 7. With only 2 as internal prime, every external factor still passes at depth 4. At depth 5, modulo 32, the middle bases 7 and 2860087 both have 60060-th power 1. This forces $Y_1\equiv49\bmod32$, incompatible with $32\mid Y_0$. This additional threshold concerns divisibility only.

Taken together these computations give the equivalence in Section 1 for **every** $B$ in these 16 cases for either choice of lower bounds. They make no assertion about the smallest external factor. The outstanding general question is whether every false pattern admits such a finite obstruction without a conjectural input.

Prepared with ChatGPT for Mateo Cebrian Fraile's project, building on the project's [mixed tests](MIXED_CHARACTERS.md) and Luis Cebrian Fraile's [linked exponents](LINKED_EXPONENT_SIEVE.md).
