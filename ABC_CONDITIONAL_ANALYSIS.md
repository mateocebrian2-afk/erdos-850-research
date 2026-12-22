# Does abc alone settle #850? A negative result

Notation: x<y, rad(x+i)=rad(y+i)=r_i for i=0,1,2, d=y-x, R=rad(y(y+1)(y+2)).
No human review; the general problem remains open.

## What is forced
Every prime of x+i divides y+i, hence d. So r_i | d for each i, and R | d, so d >= R, in particular R(y)<y.
Also R(x)=R(y), so R(x) <= d as well.

## The direct abc triples are vacuous
Take a+d=c with a=x+i, c=y+i, g=gcd(a,d), and apply abc to (a/g, d/g, c/g). The primes of a/g and c/g lie in r_i, but d/g has an unconstrained cofactor: d=R*m with m arbitrary, so rad(d/g) can be as large as d/g. abc then gives only
y < K (r_i * rad(d))^(1+eps),
which is true for any d >= R. There is no contradiction, and no finiteness either.

The two-coordinate version already has solutions that abc does not exclude: x=75, y=1215 gives rad(x)=rad(y)=15, rad(x+1)=rad(y+1)=38, with d=1140=2^2*3*5*19 and R=570 | d, cofactor m=2.

## What abc does give
abc gives R(n) > n^(1-eps) for consecutive triples, but #850 needs the sharp R(n)<n, and R(n)<n is not excluded by abc. The gap between n^(1-eps) and n is exactly the room left for a solution.

## Conclusion
The conditional route through the three triples (x+i, d, y+i) closes nothing. The only additional structure is the quadratic identity (x+1)^2 - x(x+2) = 1 (the Pell structure), whose abc route already stops at Wieferich-type primes (PELL_EXCESS_BARRIER.md). A conditional theorem would need an input stronger than abc, for example control of the cofactor m, which we do not have.
