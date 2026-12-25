"""Audit 4a >= 15v. Generate D first and locate small factors by division."""
from math import isqrt, gcd

def params():
    # Trial division for the bases. E ranges over descending powers.
    for p in range(2, 2**20+1):
        if any(p % u == 0 for u in range(2, isqrt(p)+1)):
            continue
        D = p
        while D <= 2**121:
            E = D
            while E > 1:
                F = D//E
                if E <= 2**27 and (F>2 or D<=2**19):
                    yield p, D, F
                E //= p
            D *= p


def check_pair(p, D, M, N, c, h, l):
    Q = D*M
    g = N*Q//h
    assert l*(l+g) == h*h*M*Q + c*N
    for m, k in [(l, l+g), (l+g, l)]:
        if gcd(m,p)>1 or (k*Q)%h:
            continue
        delta = c*h if m==l else -c*h
        x = m*Q
        y = x*M*Q**3
        r, rem = divmod(y-delta, x-delta)
        assert not rem
        if pow(x-delta,r.bit_length(),r)==0:
            raise ArithmeticError("two supports", x,y,delta)


def tail(p,D,F):
    # For N>8192 solve the original polynomial by binary search.
    E = D//F
    if E>=2**14 or D*E**3>2**92 or F<=2**36:
        return 0
    M = D*D*F
    end = min(2**14//E, F//2**36)
    total=0
    for w in range(1,end+1):
        if w**3*E**3*D>2**92:
            break
        for h in (1,2):
            B = h*(h**7*M+w)**2
            for c in (-1,1):
                a, b = 8193, min(2**27//E, isqrt(isqrt(65536*F//w)))
                # The upper bound from wN^4 <= 65536F already implies
                # 8N^3 < M in the tail. Verify before using monotonicity.
                assert 8*b**3 < M
                while a<=b:
                    n=(a+b)//2
                    val=(M*w+h*c*n**3)*(D*n*n+2*h**4)**2
                    if val>B:b=n-1
                    elif val<B:a=n+1
                    else:
                        total+=1
                        t,r=divmod(h**7*M+w,D*n*n+2*h**4)
                        l,s=divmod(h**3*M-t,n)
                        if not r and not s and l>0 and n%p and n*D*M%h==0:
                            check_pair(p,D,M,n,c,h,l)
                        break
    return total


def check():
    roots=large=0
    for p,D,F in params():
        M=D*D*F
        Q=D*M
        E=D//F
        if D>16384:
            large+=tail(p,D,F)
            top=min(8192,isqrt(isqrt(65536*F)))
            if F>2**33+4*top**7: continue
            if F>2:
                while top and D>2048*top**3 and (top**8*E**2>2**33*D or
                      (D>256*top**5 and E*top**4>2**17)):
                    top//=2
                    if top==0 or D<=2048*top**3 or (top**8*E**2<=2**33*D and
                            (D<=256*top**5 or E*top**4<=2**17)):
                        top=2*top+1
                        break
            if F>2**33+4*top**7:continue
        elif D>32:
            top=isqrt(192*M//D)
        else:
            top=8*M*Q//(Q-2)
        for N in range(1,top+1):
            if N%p==0:continue
            if D>16384:
                if N**4>65536*F:break
                W=(65536*F//N**4)**2
                if W+1024*N**3<D:continue
                if F>2 and W+64*N**3*(D*N*N+16)<D*D:continue
            for h in (1,2):
                g,r=divmod(N*Q,h)
                if r:continue
                for c in (-1,1):
                    a=h*h*M*Q+c*N
                    if a<=0:continue
                    if (g*g+4*a)%7 not in (0,1,2,4):continue
                    l=min(a//g,isqrt(a))
                    while l*(l+g)>a:
                        l=(l*l+a)//(2*l+g)
                    if l>0 and l*(l+g)==a:
                        roots+=1
                        check_pair(p,D,M,N,c,h,l)
    print("small roots, tail polynomial roots, two supports:",roots,large,0)


if __name__=="__main__":
    check()
