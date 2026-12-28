# A weighted restriction for three matching supports with arbitrary multiplicities

Supplementary argument for review. It uses no spectral input and is independent of the height bound in README.md. Here the prime supports must agree in both directions.

Let integers 3 ≤ N < M satisfy equality of prime supports for X_i = N+i, Y_i = M+i in each of the positions i = −1,0,1. Write H = log₂ N ≥ 10¹⁷ and 3.70 ≤ h = log_N M ≤ 3.78. For primes p at position i put a_p = ν_p(X_i) log_N p, b_p = ν_p(Y_i) log_N p and t_p = b_p/a_p, with the position understood. Set x_i = ∑a_p and y_i = ∑b_p. Then |x_i−1|, |y_i−h| ≤ 1/H. Define

    g_i(t) = ∑_p min(t a_p,b_p),
    E_i = ∑_p a_p g_i(t_p) = ∑_{p,q} min(a_p b_q,a_q b_p),    S = ∑_i E_i.

All sums of pairs are ordered. No individual multiplicity ratio, quotient shape or minimum mass is assumed.

**Claim.** S < h + .519. Moreover, if S > h + .03, there are integers 15 ≤ A ≤ 483, 1 ≤ B ≤ 130 satisfying |B h − A| < 10⁷/H. Thus S ≤ h + .03 off explicit narrow intervals. This statement leaves low energy open. The final sections below give a rise condition even at low energy.

## First polynomial

Assume S > h + .03. Put λ = 5000/S. Use all monomials X^j Y^l of weight j+hl ≤ 4999. At each point (−i,−i), require that the coefficients of the translate in U=X+i, V=Y+i vanish for indices (j,l) with j+t_p l < λ g_i(t_p) for some p at this point.

For the row count, sort the primes by nondecreasing t_p. In the plane (l/λ,j/λ), the top boundary of the forbidden region starts at (x_i,0), traverses the vectors (−a_p,b_p) in that order and ends at (0,y_i). Indeed, each segment lies on the indicated line for p, with the graph being the maximum of the lines. Hence its area is ∑_{p} a_p ∑_{q before p} b_q + ∑_p a_p b_p/2 = E_i/2. Every forbidden point with both coordinates positive has a unit square to its lower left within the region in the unscaled coordinates. Counting the axes separately, there are at most

    R ≤ λ² S/2 + λ(3+3h+6/H)+3 ≤ (12500000+5000·14.35)/(h+.03)+3 < 3500000

rows. There are C ≥ 4999²/(2h) columns by covering the weight triangle with unit squares and C < 7000000 by bounding both exponents separately. The excess C−R is greater than 5800. The lower bound as a function of h is smallest at 3.78, as follows also by multiplying it by h before comparing with 5800.

Entries are integers of absolute value ≤2^5000 by the binomial theorem. For an R by C system with entry bound 2^b, a nonzero integer solution with all coordinates of absolute value <2^T exists whenever (C−R)T > R(b+log₂ C+2). Compare images of the integer box [0,2^T)^C and subtract two vectors with the same image. We can take T = 3200000. Call the resulting nonzero polynomial F.

If F(N,M) ≠ 0, the local conditions give log_N |F(N,M)| ≥ λ S − 2λ/H. Indeed, the only prime appearing twice is possibly 2. In that case discard the endpoint with ν₂(Y_i) = 1, which contributes a₂ g_i(t₂) ≤ b₂ x_i < 2/H for the prime 2. This lower bound contradicts log_N |F(N,M)| ≤ 4999 + (3200000+23)/H.

Take a primitive irreducible integer factor f of F with f(N,M)=0. Its weighted degree D is at most 4999, by additivity for products. Its coefficient 1-norm, even after any of the three translations, is <2^(10⁷). Indeed X=z, Y=z^5000 preserves coefficients of F and both factors by the bound on deg_X, and the degree after substitution is less than 6760000 (in fact weight bounds give a smaller value). For an integer univariate product the coefficient 1-norm of a factor is ≤2^degree times the 1-norm of the product. This follows by multiplicativity of leading coefficient in modulus times the product of max(1,|root|), which is at least 1 for integer factors and bounded above by the 1-norm. The latter follows by replacing each factor z−α with |α|<1 by 1−conjugate(α) z and using the mean value at zero. Translation costs less than 5000 bits. Neither variable can be missing from f by the univariate root bound and H ≥ 10¹⁷.

The largest weight of f has a second monomial at distance <10⁷/H, since otherwise the leading term dominates at (N,M). In particular D ≥ 15. For D<15 the exponents are j≤14 and l≤4, and distinct monomials have weight difference at least .1 throughout the interval of h.

## A local inequality for every real slope

Let z_i(t) be the minimum weight j+tl of a nonzero term of f(U−i,V−i). We prove for every t>0, with η=.001,

    z_i(t) ≥ (D/h)(g_i(t) − η(1+t)).

Suppose it fails. Write z=z_i(t), g=g_i(t),

    m=2Dt/[η(1+t)],       q=mg/t−1.

Then q>2D−1>D, and q,m,m/t<10100000, using g≤tx_i. Use a monomial order given by increasing weight (1,h), with lexicographic tiebreak. Denote by X^rY^s the leading monomial of f, so r+hs=D. Use as unknowns the coefficients of a polynomial G supported in weight ≤q on monomials not divisible by X^rY^s. Any nonzero such G is coprime to f by multiplicativity of the leading monomial. The number of these unknowns is at least

    ∑_{a<r}(q−a)/h + ∑_{b<s}(q−r−hb) ≥ D(q−D/2)/h,

where exponents are nonnegative. Include the coefficients of W(U,V) of weight j+tl < m−z and require

    G(U−i,V−i)+f(U−i,V−i)W(U,V)

to have all coefficients of weight <m zero. A nontrivial solution has G≠0, since minimum weights add for products. For a monomial U^e V^l of f's translate of minimum weight z, the rows divisible by this monomial are in bijection with the columns of W. Thus the number of rows minus the number of W columns is at most

    e(m/t+1)+l(m+1) = zm/t+e+l ≤ zm/t+D,

since e+l≤D by total degree. This works also for t<1. The excess of all columns over rows is therefore strictly greater than

    D(q−D/2)/h − D(g−η(1+t))m/(ht) − D
    = 1.5D²/h − D/h − D > .30D²,

using D≥15. The row count is ≤m²/(2t)+m+m/t+1 ≤501000D² by the triangle and axes bound and t/(1+t)²≤1/4. There are fewer than 2^49 columns using q,m,m/t<10100000. Entries have absolute value ≤2^10100000 by translation and the bound on f. The same integer box argument permits T=1.8·10¹³.

Evaluating the expression at X=N,Y=M removes the summand with f. Each surviving monomial contributes j a_p+l b_p ≥ m min(a_p,b_p/t) at prime p. This uses only the single position i. If G(N,M)≠0, its absolute value is ≥N^(mg/t)=N^(q+1), impossible by the size of its coefficients and H. Thus G(N,M)=0. But the nonzero resultant in Y has root N and log₂ of 1-norm at most

    1352·(1.8·10¹³+30) + 3000000·10⁷ + 10⁸ < 3·10¹⁶.

Here deg_Y f≤1351 and deg_Y G<3000000, and the factorial of the matrix size costs <10⁸ bits. If G is independent of Y the same bound holds directly. The root bound gives a contradiction. This proves the claimed local inequality, without any upper or lower cutoff on t.

## Using a derivative

The polynomial f_X does not vanish at (N,M), since f is irreducible, depends on X, and the same resultant bound applies to f and f_X. Its weighted degree is ≤D−1 and the logarithm in base two of its norm is <10⁷+15. At each prime of each position the local valuation of its value, multiplied by log_N p, is at least a_p(z_i(t_p)−1), by differentiating the translate. Again omit the contribution of the repeated prime 2 at the endpoint with w=1. The loss from the energy sum is at most 2/H. Bounding the total subtracted mass by the full sum of the x_i gives

    D−1+(10⁷+15)/H ≥ D/h [S−2/H−η(3+3h+6/H)] − 3 − 3/H.

Hence S < h + 2h/D + .01435, and in particular S < h+.519. If S>h+.03, then D<484. The two near-leading monomials of f yield |B h−A|<10⁷/H with 1≤B≤130 and A≤483 by the bounds on their exponents. If A≤14 then B≤3 and the small denominator check again rules this out.

## Sharpening the degree and forcing extreme rises

Under S>h+.03, we have just proved D<484 and deg_Y f≤130. Run the same local argument for all t>0 with η=.0002. Here m,m/t,q<4900000 and the rows number at most 12600000 D². The same excess >.30D² and entry bound 2^(10⁷) give T=4.3·10¹⁴. The log₂ norm of the resultant is bounded above by

    130·(4.3·10¹⁴+30) + 3000000·10⁷ + 10⁸ < 10¹⁷.

The derivative now gives S < h+2h/D+.00287, hence S<h+.507 uniformly. Under S>h+.03 it also gives D<279 and thus deg_Y f≤75. The integers in the first claim can be tightened to 15≤A≤278 and 1≤B≤75.

Finally choose only t=1000 and η=.00001. We have m<56000000, q<212000 by g≤y_i. The number of rows divided by D² is at most

    2t/[η²(1+t)²] + 2/(15η) + 1/15² < 20100000.

There are fewer than 2^53 columns. The entry bound is still 2^(10⁷), since only the columns of G involve a new translation, with degree at most q. Take T=6.8·10¹⁴. The log₂ norm of the resultant is below

    75·(6.8·10¹⁴+30) + 3000000·10⁷ + 10⁸ < 10¹⁷.

If g_i(1000)≥h−.0031, the local bound forces z_i(1000)>D−1, because 279·(.0031+.01001)<3.70. For s=−i, the nonzero polynomial f(X,s) is therefore c(X−s)^e with e=deg_X f and e>D−1. Both the coefficient of X^e and that of X^(e−1) in f are constant as polynomials in Y, since (e−1)+h>D. Thus two such positions are impossible, since they give two different coefficients −ces. For at least two distinct positions we conclude

    ∑_p (ν_p(Y_i)−1000ν_p(X_i))_+ log_N p = y_i−g_i(1000) > .003.

This sharpens the exceptional alternative under S>h+.03, irrespective of individual decreases. The two positions can vary with N.

## Example with no decreases

If all 1≤t_p≤29.6, the elementary inequality

    min(t,u) ≥ 1+(t−1)(u−1)/28.6

gives S ≥ ∑_i [x_i²+(y_i−x_i)²/28.6] ≥ 3+3(h−1)²/28.6−100/H > h+.03. For the last comparison the difference is decreasing up to h=3.78, where its value before rounding exceeds .0006. This contradicts the preceding two-position conclusion. Hence at least one ratio ν_p(Y_i)/ν_p(X_i) must exceed 29.6 whenever all X_i divide the corresponding Y_i.

## Unconditional rise bounds with arbitrary decreases

For k=2 or 3 choose any k of the three positions. Write U=3.67k. At least one chosen position satisfies

    ∏_p p^((ν_p(Y_i)−U ν_p(X_i))_+) > N^.0001.

Indeed, if S>h+.03, any such set intersects the two positions in the preceding conclusion, and U<1000. If S≤h+.03, use min(t,u)≥min(t,U)min(u,U)/U for nonnegative t,u. If all k chosen positions violated the claim, then g_i(U)≥h−.0001−1/H for each, whence

    S ≥ ∑_{i chosen} g_i(U)^2/U ≥ (h−.0001−1/H)^2/3.67 > h+.03.

The last difference is increasing and already positive at h=3.70. Thus a rise exceeding 11.01 occurs, and rises exceeding 7.34 occur at two distinct positions. These claims require neither divisibility of Y_i by X_i nor a bound for decreases.
