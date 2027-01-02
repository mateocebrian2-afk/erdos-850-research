from math import gcd
from sympy import Poly, symbols, Matrix, ZZ, Rational
x=symbols('x')
# SymPy 1.14's pure Python rational may go through a float in math.floor.
# Supply exact rounding and verify the integer transformation afterwards.
import sympy.polys.matrices.lll as sympy_lll
sympy_lll.mfloor=lambda a:int(a.numerator)//int(a.denominator)
def F(n):return n*(n*n-1)
def irreducible_poly(q0,q1,D):
    assert q0>1 and q1>1 and gcd(q0,q1)==1
    Q=q0*q1; lam=q0*pow(q0,-1,q1)
    coeff=[lam*(D**3-D),3*lam*D**2-1,3*lam*D,1]
    return Poly(sum((c%Q)*x**i for i,c in enumerate(coeff)),x,domain=ZZ),Q
def common_free(a,b):
    # remove from b every prime factor shared with a, without factorization
    while (g:=gcd(a,b))>1:b//=g
    return a,b

def lattice_certificate(P,Q,X,m=3,t=0):
    d=P.degree()
    ps=[P**j for j in range(m+1)]
    gs=[Poly(x**k*ps[j].as_expr()*Q**(m-j),x,domain=ZZ) for j in range(m) for k in range(d)]
    gs += [Poly(x**k*ps[m].as_expr(),x,domain=ZZ) for k in range(t)]
    n=len(gs)
    A=Matrix([[int(g.nth(k))*X**k for k in range(n)] for g in gs])
    B,T=A.lll_transform(delta=Rational(3,4))
    assert T*A==B
    norms=[sum(abs(int(c)) for c in B.row(i)) for i in range(n)]
    idx=min(range(n),key=lambda j:norms[j])
    row=[int(c) for c in B.row(idx)];comb=[int(c) for c in T.row(idx)]
    assert norms[idx]>0
    if norms[idx]>=Q**m:return None
    assert all(c%(X**k)==0 for k,c in enumerate(row))
    g=Poly(sum((c//X**k)*x**k for k,c in enumerate(row)),x,domain=ZZ)
    assert g==sum((u*v for u,v in zip(comb,gs)),Poly(0,x,domain=ZZ))
    # Integer roots must occur as degree-one factors; factorization is checked
    unit,factors=g.factor_list()
    recon=Poly(int(unit),x,domain=ZZ)
    for h,e in factors:recon*=h**e
    assert recon==g
    roots=[]
    for h,e in factors:
        if h.degree()==1:
            a,b=int(h.nth(1)),int(h.nth(0))
            if b%a==0:
                z=-b//a
                if 2<=z<=X and int(P.eval(z))%Q==0:roots.append(z)
    from math import ceil, floor
    isolated=set()
    for (a,b),multiplicity in g.intervals(eps=Rational(1,2),inf=2,sup=X):
        for z in range(max(2,ceil(a)),min(X,floor(b))+1):
            if g.eval(z)==0 and int(P.eval(z))%Q==0:isolated.add(z)
    assert sorted(isolated)==sorted(set(roots))
    return dict(roots=sorted(set(roots)),degree=g.degree(),dim=n,norm_bits=norms[idx].bit_length(),threshold_bits=(Q**m).bit_length())

def demo(M,N,mode):
    D=N-M
    # Deliberately partial factors of F(M), F(N), not entire product
    q0,q1=common_free(M*M-1,N*N-1)
    assert 1<q0<F(M) and 1<q1<F(N)
    assert F(M)%q0==0 and F(N)%q1==0
    P,Q=irreducible_poly(q0,q1,D)
    if mode=='unoriented':
        # No information about side or offset is used by this polynomial.
        P=Poly(x*(x*x-1)*(x+D)*((x+D)**2-1),x,domain=ZZ)
        P=Poly(sum((int(P.nth(i))%Q)*x**i for i in range(7)),x,domain=ZZ)
    assert int(P.eval(M))%Q==0
    X=2*M # upper bound only; includes M
    print('case',mode,'M bits',M.bit_length(),'N bits',N.bit_length(),'Q bits',Q.bit_length(),'X bits',X.bit_length(),flush=True)
    for m in range(2,7):
        out=lattice_certificate(P,Q,X,m)
        if out is not None:
            assert M in out['roots'],out
            print('success',out,flush=True)
            return
    raise RuntimeError('no certificate in trial range')

if __name__=='__main__':
    demo(2**40+12345,2**41+54321,'oriented')
    demo(2**10+19,2**68+11,'unoriented')
    demo(2**30+283,2**61+337,'oriented')
