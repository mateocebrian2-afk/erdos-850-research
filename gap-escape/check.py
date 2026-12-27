"""Exact finite exclusion and auxiliary checks for Erdős #850. Standard Python 3."""
from bisect import bisect_left
from fractions import Fraction as F
from itertools import permutations, product
from math import gcd

def check(ok):
    if not ok:
        raise ArithmeticError("check failed")

def constants():
    # Main note. Use 2 < M^(1/800).
    z,b=F(1,100),F(1,800)
    check(F(19,40)-z-2*b>F(46,100))
    check(1-5*z/2-5*b>F(96,100))
    check(F(96,100)>100*(b+z/2))
    check(F(1,2)+(z+b)/2-F(1,5)<F(306,1000))
    check(800**6*2*2**(800+8)<2**960)
    check(F(99,100)*F(5,141)>F(2,57))
    check(57**99<15**99*2**200)
    # ENTRIES
    check((2*97*4)**15<2**800)
    check((2*97*4)**35<2**(800*2))
    check(F(99,100*47)>2*z and F(99,100*97)>z)
    check(1-F(6,11)-F(47,1100)==F(2,5)+F(13,1100))
    for k,gain in ((1300,1),(1000,8)):
        a=F(13*k,1100)-F(75,8)
        check(gain**a.denominator*2**a.numerator>36**a.denominator)
    check(96**2*6>4*2**13 and 2*3**2*7*11>2**10)
    check(160*2**20<2**(800*(25-11)//100))
    # FIXED
    check((1+16*z)/(1-F(1,8))==F(232,175))
    check(F(232,175)+6*z<F(7,5)<F(8,5))
    print("rational inequalities passed")

def prime_divisors(g):
    return [p for p in range(2,g+1) if g%p==0 and all(p%d for d in range(2,p))]

def powers(g,p):
    z=g*p*p
    while z < 1<<3801:
        yield z
        z*=p*p

def finite():
    count=survive=0
    for g in range(6,38):
        if len(prime_divisors(g))!=2: continue
        subtotal=0
        for p,q in permutations(prime_divisors(g)):
            nums=list(powers(g,p))
            for m in powers(g,q):
                if m < 1<<799:continue
                for n in nums[bisect_left(nums,m>>43):bisect_left(nums,m)]:
                    for k in (-1,1):
                        subtotal+=1
                        if (gcd(n-k,m-k)**2 << 42)>=m:
                            survive+=1
        print("g",g,"oriented cases",subtotal)
        count+=subtotal
    print("total",count,"surviving",survive)
    check(count==821540 and survive==0)

def consistency():
    for k in (-1,1):
        for n,m in product(range(5),repeat=2):
            if all((n==a%5)==(m==a%5) for a in (0,k,2*k)) and (m==n or (n+m)%5==0):
                check(n==m)
    for a,b in product(range(1,32,2),repeat=2):
        check(((b*b-a*a)%16==8)==((a*b)%8 in (3,5)))
    print("residue tests modulo 5 and 16 passed")
    N=0
    for k in (-1,1):
        i,j=[h for h in (-1,0,1) if h!=k]
        for n,m in product(range(5,35),range(35,81)):
            lam=m-n
            C=F((m+i-k)*(m+j-k),lam**2)
            for h,hh in ((i,j),(j,i)):
                Y=m+h-k
                X=n+h-k
                delta=hh-h
                P=C*X**2/Y
                y=F(Y,lam)
                check(P==(1+C)*Y+delta-2*C*lam)
                check(P==delta*C*(y-1)**2/(C-y*y))
                check(lam==delta*y/(C-y*y))
                N+=1
    print("rational parametrization evaluations",N)
    for D in range(2,81):
        rows=[(a,b,j) for a in range(D+1) for b in (0,1) for j in (0,1) if a+b+j<=D]
        check(len(rows)==4*D)
        for l in (2,4,8,16):
            L=l*D
            total=sum(a*(L+1-a-a//2) for a,b,j in rows)
            check(total>=4*sum(F(a)*(L+1-F(3*a,2)) for a in range(D-1)))
            check(sum(a+b+j for a,b,j in rows)==2*D*D+2*D-1)
            for J in range(1,4*D+1):
                check(4*sum(d//2 for d in range(J))<=J*(J-1))
    print("finite dimension checks through D=80 passed")

if __name__=="__main__":
    constants()
    consistency()
    finite()
