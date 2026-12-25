"""Primary enumeration for the integral F range of QUARTER_CHANGE.md."""
from math import isqrt
from cubic_change import supported


def primes():
    a=bytearray([1])*(2**20+1)
    for i in range(2,len(a)):
        if a[i]:
            yield i
            for j in range(i*i,len(a),i):a[j]=0



def params():
    for p in primes():
        E=1
        while E*p<=2**27:
            E*=p
            F=1
            while E*F<=2**121:
                D=E*F
                if D<=2**14:
                    yield p,D,E,0
                elif F<=2:
                    if D<=2**19: yield p,D,E,1
                else:
                    yield p,D,E,2
                F*=p


def limits(D,E,case):
    """Caps for scanning N directly and w in the remaining range."""
    if case==0:
        return (14*D//isqrt(E) if D>32 else 16*D**3//E),0
    F=D//E
    cap=isqrt(isqrt(2**16*F))
    if case==1: return cap,0
    tail = min(2**27//(E*8192),2**16*F//8192**4) if cap>8192 and D*E**3<=2**92 and E<2**14 else 0
    cap=min(cap,8192)
    if F>2**33+4*cap**7: return 0,tail
    if D<=2**11*cap**3: return cap,tail
    cap=min(cap,isqrt(isqrt(isqrt(2**33*D//E**2))))
    if D>2**8*cap**5: cap=min(cap,isqrt(isqrt(2**17//E)))
    if F>2**33+4*cap**7: return 0,tail
    return cap,tail


def test(p,D,M,h,N,c,l,gap):
    Q=D*M
    R=Q**3*M
    for e in (-1,1):
        m=l if c*e>0 else l+gap
        if m%p==0:continue
        X=m*Q
        Y=X*R
        if (Y-e*h)%(X-e*h) or not supported(Y-e*h,X-e*h):continue
        print("two positions",p,D,M,X,Y,X-e*h,Y-e*h,flush=True)
        for j in range(3):
            i=j-e*h
            if not 0<=i<=2:continue
            u=3-i-2*j
            if supported(X+u,Y+u) and supported(Y+u,X+u):
                raise ArithmeticError("triple",X-j,Y-j)


def check():
    count=[0]*6
    for p,D,E,b in params():
        cap,tail=limits(D,E,b)
        if not (cap or tail): continue
        count[0]+=1
        F=D//E
        M=D*D*F
        Q=D*M
        for h in (1,2):
            for N in range(1,cap+1):
                if N%p==0 or N*Q%h:continue
                if b:
                    W=65536*F//N**4
                    if D>W*W+4*h**8*N**3:continue
                    if M>h*(W*W+N**3*(D*N*N+2*h**4)**2):continue
                    if F>h and D*D>W*W+4*h**4*N**3*(D*N*N+h**4):continue
                count[1]+=1
                gap=N*Q//h
                A=gap*gap+4*h*h*M*Q
                for c in (-1,1):
                    disc=A+4*c*N
                    if disc%16 not in (0,1,4,9):continue
                    root=isqrt(disc)
                    if root*root!=disc or root<=gap:continue
                    count[2]+=1
                    test(p,D,M,h,N,c,(root-gap)//2,gap)
            for w in range(1,tail+1):
                count[3]+=1
                guess=isqrt(isqrt(h**15*F//w))
                for N in (guess,guess+1):
                    if N<=8192 or N%p==0 or N*Q%h: continue
                    if (w*w-4*h**8*N**3)%D and (w*w+4*h**8*N**3)%D:continue
                    count[4]+=1
                    t,rem=divmod(h**7*M+w,D*N*N+2*h**4)
                    if rem:continue
                    l,rem=divmod(h**3*M-t,N)
                    if rem or l<=0:continue
                    for c in (-1,1):
                        if h*(t*t-c*N**3)==M*w:
                            count[5]+=1
                            test(p,D,M,h,N,c,l,N*Q//h)
    print("parameters retained, small N, roots, tail w, tail congruences, tail roots:", *count)


if __name__=="__main__":
    check()
