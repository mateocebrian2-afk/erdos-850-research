"""Check Section 6 by discriminants, using the gcd test from cubic_change."""

from math import isqrt
def primes():
    p = bytearray([1])*(2**18+1)
    for i in range(2,len(p)):
        if p[i]:
            yield i
            for j in range(i*i,len(p),i):
                p[j]=0
def parameters():
    for p in primes():
        m=1
        for b in range(1,69):
            m*=p
            if m>2**68: break
            for r in range(1,19):
                if p**r>2**18:break
                if (r+3*b)%2:continue
                q=p**((r+3*b)//2)
                if q>144*m*m:continue
                yield p,b,q,m

def scan():
    from cubic_change import supported
    count = [0]*5
    for p,b,q,mult in parameters():
        count[0] += 1
        r = mult*q**3
        for h in (1,2):
            end = h**3*mult*q//(q-h)
            if q>32*mult:
                end = min(end, isqrt(196*mult**2//q))
                if 4*end**3 < mult:
                    end = min(end, 16)
            for N in range(1, end+1):
                count[1] += 1
                if N*q%h:
                    continue
                gap=N*q//h
                for c in (-1,1):
                    prod=h*h*mult*q+c*N
                    disc=gap*gap+4*prod
                    root=isqrt(disc)
                    if root*root != disc or root <= gap:
                        continue
                    small=(root-gap)//2
                    count[2] += 1
                    for e in (-1,1):
                        m = small if c*e>0 else small+gap
                        if m%p==0:
                            continue
                        xj=m*q
                        xi=xj-e*h
                        yi=xj*r-e*h
                        if yi%xi:
                            continue
                        if not supported(yi,xi):
                            continue
                        count[3] += 1
                        print("two supports (Xj,Yj,Xi,Yi):", xj, xj*r, xi, yi)
                        for j in range(3):
                            i=j-e*h
                            if not 0<=i<=2 or xj<=j:
                                continue
                            u=3-i-2*j
                            if supported(xj+u,xj*r+u) and supported(xj*r+u,xj+u):
                                count[4]+=1
                                print("survivor",p,b,q,mult,i,j,xj-j,xj*r-j)
    print("parameters, N tests, roots, two supports, three supports:", *count)
    if count[4]:
        raise ArithmeticError("unexpected match")
if __name__=="__main__":
    scan()
