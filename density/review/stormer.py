from math import isqrt
def fund(D):
    a0=isqrt(D); m,d,a=0,1,a0
    p0,p1=1,a0; q0,q1=0,1
    while p1*p1-D*q1*q1!=1:
        m=d*a-m; d=(D-m*m)//d; a=(a0+m)//d
        p0,p1=p1,a*p1+p0; q0,q1=q1,a*q1+q0
    return p1,q1
def primes(n):
    s=set();p=2
    while p*p<=n:
        while n%p==0: s.add(p); n//=p
        p+=1
    if n>1: s.add(n)
    return s
def supported(y,P):
    for p in P:
        while y%p==0: y//=p
    return y==1
viol=0; fundok=0; nsf=0
for D in range(2,1500):
    if isqrt(D)**2==D: continue
    P=primes(D)
    x1,y1=fund(D)
    if supported(y1,P): fundok+=1
    x,y=x1,y1
    for n in range(2,7):
        x,y=x*x1+D*y*y1, x*y1+y*x1
        if supported(y,P): viol+=1; print("violation D",D,"n",n)
    if any(D%(p*p)==0 for p in P): nsf+=1
print("nonsquare D<1500 checked; non-squarefree among them:",nsf,"; violations (power>=2 Stormer-supported):",viol,"; fundamental itself supported:",fundok)
