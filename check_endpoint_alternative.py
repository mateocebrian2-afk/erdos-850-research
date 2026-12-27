"""Exact checks for ENDPOINT_ALTERNATIVE.md. Use Python 3, assertions enabled."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Enable assertions")

z = 2**27
assert (17*100)**5 * (z+2)**9 < (213*8)**5 * z**9
assert 51*(z+1) < 52*z
assert 213**175 < (2**191)*100**175 and 52**35 < 2**200
assert 2*4664*397 > 821*4457 and 2*4664*53 > 821*509
assert 2*220*53 > 821*5
assert (3**2)*(18**3)*8 == 648**2 < 26**4
for L,K,u,v in [(Q(16,3),Q(16,3),4680,536),(4,11,4724,591),
                (Q(15,4),16,4731,605),(Q(9,2),7,4814,577)]:
    a,b = 175*L-202,175*K-202
    det = a*b-132**2
    assert min(a,b,det)>0
    V,R = Q(b+132,det),Q(a+132,det)
    assert a*V-132*R == b*R-132*V == 1
    large,small = 397*V+222*R,53*V+18*R
    assert large*4532>u>4679 and small*4532>v>527 and small*220>5
    print("Excluded",L,K,"lower bounds at zero",large*4532,small*4532)
for r in range(1,151):
    for s in range(1,151):
        g=min(r,s)
        a,b=r-g,s-g
        u,w=min(g,b),min(2*g,b)
        assert w<=2*u and g+w==min(s,3*r)
        assert a<=max(0,r-2*s)+(g-u)
        if 2*r<=5*s:
            assert 5*g>=2*r+3*u
            assert max(0,r-2*s)<=r//5
        if 3*s<=10*r:
            assert 7*u>=3*b and 7*w>=6*b
        for t in (Q(2),Q(5,2),Q(3),Q(16,3),Q(11)):
            assert max(0,r-2*s)<=max(0,r-t*s)+(t-2)*(g-u)
            if s<=r*t:
                assert b<=u*(t-1)
print("Numerical constants and sample local valuations passed.")
