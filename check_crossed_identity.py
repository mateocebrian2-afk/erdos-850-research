"""Exact symbolic and local checks for CROSSED_PRIMES.md (Python 3 + SymPy)."""
from fractions import Fraction as Q
import sympy as sp

if not __debug__:
    raise RuntimeError('Assertions required')


def phi(u,v):
    P=v**4-10*v**3+64*v**2-384*v+1024
    return (P-u*v**4/4)**2/(v**5*(8-v))


def reconstruct(U,V):
    """Least representatives of N,M,D and the modulus. Necessary tests only.

    Use on factored-size candidate inputs. An inconsistent local denominator
    or a failed necessary condition raises ValueError.
    """
    if min(U,V)<=8:
        raise ValueError('small quotient')
    residues=[0,0,0]
    mod=1
    for A,B,sign in [(U,V,1),(V,U,-1)]:
        parts=sp.factorint(A)
        z=Q(8,B)-1
        psi=phi(Q(A),Q(B))
        for p,k in parts.items():
            if p==2 and k<3:
                continue
            t=int(p)**(int(k)//3+1)
            for i,f in enumerate((sign*z,Q(sign),psi)):
                value=f.numerator*pow(f.denominator,-1,t)
                residues[i]+=mod*((value-residues[i])*pow(mod,-1,t)%t)
            mod*=t
    return (*residues,mod)


def verify_algebra():
    x,y,u,v=sp.symbols('x y u v')
    n=(2+x)**3/v-1
    a=n-1
    T=u-3*x**2+3*x*a-a**2
    f=4*(n**3*(n+1)-T)**2/(n*(1+x)**3*(n+1)**2)
    assert sp.cancel(f.subs(x,0)-phi(u,v))==0
    assert sp.cancel((u-3*x**2+3*x*y-y**2).subs(u,x**3/y)-(x-y)**3/y)==0
    num,den=sp.fraction(sp.cancel(f))
    assert sp.Poly(den.subs(x,0),u,v).eval({u:0,v:4})%3!=0
    for j in (1,2):
        c=sp.cancel(sp.diff(f,x,j).subs(x,0)/sp.factorial(j))
        top,bot=sp.fraction(sp.cancel(c/3))
        assert sp.Poly(top,u,v,domain='ZZ') is not None
        assert bot.subs(v,4)%3!=0
        if j==1:
            assert sp.expand(c.subs(v,4)+3*(u-2)*(3*u+8))==0
            assert c.subs({v:4,u:0})==48
    print('Substitution and Taylor coefficients OK')


def val(t,p):
    if not t:
        return 10**6
    def order(n):
        k=0
        while n%p==0:
            n//=p
            k+=1
        return k
    return order(t.numerator)-order(t.denominator)


def check(p,a,b):
    n,m=1+a,1+b
    u,v=Q(b**3,a),Q((2+b)**3,2+a)
    d=Q(4*((m-n)**3-n**3*(n**2-1))**2,n*m**3*(n**2-1)**2)
    r,s=val(a,p),val(b,p)
    assert 3*s>r and val(d,p)>=0
    error=val(d-phi(u,v),p)
    assert val(n-(8/v-1),p)>=s
    if p==2:
        assert error>=s
    else:
        assert error==s+int(p==3)
        if s>r:
            assert val(v-4,p)==r
            assert val(d-phi(Q(0),v),p)==error


def samples():
    odd=two=0
    for p in (3,5,7,11,13,17,19,23):
        for s in range(1,10):
            for r in range(1,3*s):
                for i in (1,2,p+1):
                    for j in (1,2,p-1):
                        check(p,i*p**r,j*p**s)
                        odd+=1
    for s in range(2,15):
        for r in range(1,3*s-2):
            for i in range(1,32,2):
                if val(2+i*2**r,2)>3:continue
                for j in (1,3,7):
                    check(2,i*2**r,j*2**s)
                    two+=1
    print('Local samples, odd:',odd,'dyadic:',two)


def crt_samples():
    # Synthetic local data, not matching triples.
    for U,V,i,j in [(25,9,5,3),(32,49,4,7),(625,729,25,27)]:
        n,m,d,k=reconstruct(U,V)
        assert k==i*j and all(0<=a<k for a in (n,m,d))
        assert (n+1-8*pow(V,-1,i))%i==0 and (m-1)%i==0
        assert (1-n-8*pow(U,-1,j))%j==0 and (m+1)%j==0
        for a,b,t in [(U,V,i),(V,U,j)]:
            v=phi(Q(a),Q(b))
            assert (d*v.denominator-v.numerator)%t==0
    print('Synthetic CRT tests OK')


def constants():
    assert 60000*34<2**21
    assert 3*2**31+2**22*256<=2**33
    assert 5*2**31+4*2**22<2**34
    assert 2*2**21*2**34<2**58
    assert 2**64*9 < 8*65*3**65
    assert 34*100+100+8 < 255*32
    assert 5*Q(11,9)-Q(17,3)==Q(4,9)
    assert 2**(27*4//9)>16
    assert Q(41,10)**2<32
    assert (2**31-1)*4<2**54
    assert (4*pow(2,31,2**31-1)-4)%(2**31-1)==0
    print('Height, modulus and rounding checks OK')


if __name__=='__main__':
    verify_algebra()
    samples()
    crt_samples()
    constants()
