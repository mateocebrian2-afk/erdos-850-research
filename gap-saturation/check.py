"""Exact margins and small synthetic tests. Python 3.9+, assertions enabled."""

from fractions import Fraction as F
from itertools import product
from math import gcd, lcm

if not __debug__:
    raise RuntimeError("Run without -O")


def margins():
    z = F(1, 100)
    assert 1 - 4*z > (2*z+z)/4
    lower = 1-z-z/2-z*z/4-4*z*z-4*z*z/3
    assert lower > F(".984")
    slack = z+F(19,12)*z*z
    assert slack == F(1219,120000)
    assert slack + z < F(".021") < F(".32")
    assert 2 - 4*z > 0 and 2*F(".99")-1 == F(".98")
    assert slack < F(".984")/96 < 4*F(1,5)*F(2,5)
    assert F(".984")/96-slack == F(11,120000)
    print("Individual lower bound", lower, "slack", slack,
          "margin at 97 at least", F(11,120000))
    # Equality of polynomials of degree at most two in each variable.
    grid = (-1, 0, 1)
    count = 0
    for c,z,h,d,b,a,eta,D in product(grid, repeat=8):
        T = F(1-c-z+d,2)
        x1,x2,x3 = (T+D)/2,(T-D)/2,1-eta-b-T
        y1 = 2*x1+F(z-h-d+a,2)
        y2 = 2*x2+F(z-h-d-a,2)
        actual = 4*(x1*y1+x2*y2+x3*c)
        formula = (1-z-h+3*c*c+3*c*z+c*h+z*h-4*c*(eta+b)
                   + d*(1-3*c-h)+4*(D+F(a,4))**2-F(a*a,4))
        assert actual == formula
        assert 3*c*c-4*c*b+F(4*b*b,3) == F((3*c-2*b)**2,3)
        count += 1
    print("Balance identity on a determining grid", count)


def counts():
    assert [z*sum(7-b-j for b,j in product(range(2),repeat=2))
            for z in (33,37)] == [792,888]
    assert 13*(7+5)==156
    for x,y,l,a in product([F(1,5),F(1,4)], [F(2,5),F(1,2)],
                           [F(99,100),F(1)], [F(1,2),F(96,97),F(1)]):
        coef = l*a/(4*x*y)
        u = 2*x*y/(a*l)
        assert 2*coef*u == 1 and coef*u*u-u == -x*y/(l*a)
    # Strictly below the threshold. Compare the union of unit cells
    # to the triangles of levels R and R+x+y.
    total = 0
    for x,y,R in product(range(1,8),range(1,10),range(1,40)):
        number = sum((R-1-i*x)//y+1 for i in range((R-1)//x+1))
        assert R*R <= 2*x*y*number <= (R+x+y)**2
        total += 1
    print("Old dimensions 792 888 156, minima OK, triangle tests",total)
    tests = 0
    for vprime in range(2,33):
        for v,h,j in product(range(1,vprime),range(40),range(4)):
            b = j-h*v//vprime
            assert j*vprime <= h*v+b*vprime < (j+1)*vprime
            assert h+b >= 0 and 2*h+b >= 0
            tests += 1
    print("Floor tests",tests)


def parity():
    cnt = [0,0]
    # Complete mod 4 tables (positive representatives) for the two
    # prime bases, G even. Test all nonzero residues of Q mod 5.
    for A,B,C,E,G,Q,k in product(range(1,5),range(1,5),range(1,5),
                                  range(1,5),[0,2],range(1,5),[-1,1]):
        if (C-A)%2 or (E-B)%2:
            continue
        n = 2**A*3**G*Q**B % 5
        m = 2**C*3**G*Q**E % 5
        if n != m or (n-k)%5 not in (2,3):
            continue
        # The excluded square H/n.
        if (C-A)%4 == 0 and (E-B)%4 == 0:
            continue
        assert (E-B)%4 == 2
        cnt[0] += 1
        # The excluded squares H and H/2.
        if ((B+E)//2)%2 == 0 and G%2 == 0:
            continue
        assert B%2 == E%2 == 0
        # For k positive the sign criterion excludes n or n/2 square.
        if k == 1:
            continue
        t = 2**(A%2)
        assert (n-t)%5 == 0
        if G==0:
            assert any(a%4 == A%2 and b%4 == 0 for a,b in [(A,B),(C,E)])
        cnt[1] += 1
    assert min(cnt)>0
    print("Parity patterns before H tests and after k restriction",*cnt)


def tests_of_relations():
    # Synthetic finite groups. Check lattice indices including a
    # nontrivial kernel. No global matches or asymptotic tests here.
    count = [0,0]
    for q in (7,11,13,17,19,23,29,31):
        def order(a):
            return next(i for i in range(1,q) if pow(a,i,q) in (1,q-1))
        h2 = lcm(order(2),order(3))
        h3 = lcm(h2,order(5))
        pairs = [(a,b) for a,b in product(range(8),repeat=2)
                 if (2**a*3**b)%q in (1,q-1)]
        third = [(a,b) for a,b in product(range(-4,5),range(1,12))
                 if (pow(2,a,q)*pow(5,b,q))%q in (1,q-1)]
        for ((a,b),(c,d)),(beta,D) in product(product(pairs,repeat=2),third):
            J = abs(a*d-b*c)
            if J == 0:
                continue
            assert J%h2 == 0 and J*D%h3 == 0
            if J*D == h3:
                assert gcd(J,D*gcd(a,b,c,d),beta*b,beta*d)==1
                if beta==0:
                    assert gcd(J,D)==1 and order(5)==D
            count[int(J*D == h3)] += 1
    assert min(count)>0
    print("Group tests with nontrivial and trivial kernels",*count)
    for l in [2,3,5,7,97,103,157]:
        for h in range(l):
            a,b = (2*h)%l,(-h)%l
            assert (a-2*h)%l == (b+h)%l == 0
            assert (b==0) == (h==0)
    print("Reduction of the V exponent OK")


if __name__ == "__main__":
    margins()
    counts()
    parity()
    tests_of_relations()
