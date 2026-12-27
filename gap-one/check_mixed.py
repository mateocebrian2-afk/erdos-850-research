"""Checks for MIXED.md. Uses arbitrary centers, without assuming matching."""
from fractions import Fraction as F
from math import gcd


def require(value):
    if not value:
        raise ArithmeticError("failed check")


def run():
    count = 0
    for N in range(3,103):
        for delta in range(1,101):
            M = N+delta
            for i,j,k in [(-1,0,1), (0,1,-1)]:
                xi,xj,yi,yj = N+i,N+j,M+i,M+j
                gi,gj = gcd(xi,yi),gcd(xj,yj)
                a,b = xi*yj//(gi*gj), xj*yi//(gi*gj)
                d = b-a
                require(gcd(a,b)==1 and d*gi*gj==delta)
                tr = F(2*(a+b),d)
                require(tr==F(4*xi*xj,delta)+2*(xi+xj))
                require(tr==F(4*yi*yj,delta)-2*(yi+yj))
                require(tr-2==F(4*a,d) and tr+2==F(4*b,d))
                R = F(delta**2,yi*yj)
                W,Z = R.numerator,R.denominator
                Q = Z-W
                require(Z==(yi//gcd(xi**2,yi))*(yj//gcd(xj**2,yj)))
                n,m,S = N+k,M+k,i+j-2*k
                require(Q*delta**2-W*(2*n+S)*delta-W*(n*n+S*n+2)==0)
                require((Q*delta**2-S*W*delta-2*W)%n==0)
                require((Z*delta**2-2*W)%m==0)
                require((int(delta*tr)-8-2*S*delta)%n==0)
                require((int(delta*tr)-8+2*S*delta)%m==0)
                count+=1
    print("Crossed products, traces and two quadratics:",count)
    s=F(11,14)
    def cost(u):
        return (1-u)**2/3+F(1,16)*(1+max(0,2*u-1)**2)
    require(cost(s)==F(11,112) and (1-s)**2/2==F(9,392))
    for j in range(141):
        u=F(j,140)
        if u>=F(1,2):
            require(cost(u)==F(11,112)+F(7,12)*(s-u)**2)
        require(cost(u)>=cost(s))
    print("Stationary point",s,"| cost",cost(s),"| prime weight",(1-s)**2/2)
    print("Finite arithmetic only. No analytic estimate or matching triple certified.")


if __name__=="__main__":
    run()
