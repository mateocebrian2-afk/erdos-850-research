"""Exact checks for the sign estimates. Run with Python 3 and SymPy."""
from fractions import Fraction as F
from math import gcd, prod
import sympy as sp

def require(ok):
    if not ok:
        raise ArithmeticError("check failed")

def constants():
    require(6**100>2**256 and 4*5<5**2 and 4*5*6<2**100)
    u,v=F(1,256),F(1,100)
    require((1-u-v)/2-4*v>F(1,32))
    require(F(1,2)-5*u/2-3*v/2>F(19,40))
    require(1-2*u-v>100*(u+v/2))
    require(1-u-100*(u+v/2)>F(17,200))
    require(F(19,40)-39*v==F(17,200)>2*u+v)
    print("small range and eight-prime slack checks passed")
    for alpha, beta, goal in [(F(1,100),F(1,256),F(1,32)),(F(1,50),F(0),F(0))]:
        gap=F(1,4)-F(41,8)*alpha-3*beta-goal
        r=(1+beta)*(6*beta+2*alpha)/2
        require(gap>0 and gap**2>r)
        require(F(1,4)-F(21,4)*alpha-4*beta>goal)
        print("alpha",alpha,"beta",beta,"goal",goal,"squared slack",gap**2-r)
    s=F(11,14)
    A=1-s
    P=A*A/2
    ell=F(11,112)
    C=ell-2*P
    require(C-P==F(23,784) and ell+C-P==F(100,784))
    for t in range(1,65):
        require(t*A*A-4*(C-P)==F(9*t-23,196))
        require((t*A*A/4<=ell+C-P)==(t<=11))
    require((3*A*A-4*(C-P))/3==F(1,147))
    print("counts",A,P,C,"checks through 64 groups")

def heights():
    x,y,d,g,ti,tj,fi,fj,ci,cj=sp.symbols('x y d g ti tj fi fj ci cj')
    b=(1+d*x*y/g)/2
    H=ci*cj*(d*x*y+g)**2-4*g*(tj*fi*cj*x*x-ti*fj*ci*y*y)
    require(sp.cancel(4*g*ci*cj*(g*b**2-tj*fi*x*x/ci+ti*fj*y*y/cj)-H)==0)
    pairs=[(a,b) for a in range(-9,10) for b in range(-9,10) if gcd(a,b)==1]
    for a,b in pairs:
        for c,d in pairs:
            require(2*max(abs(a*c),abs(a*d+b*c),abs(b*d)) >= max(abs(a),abs(b))*max(abs(c),abs(d)))
    print("biquadratic identity and",len(pairs)**2,"linear factor comparisons")

def valuations():
    n=0
    for p in (2,3):
        overlap=int(p==2)
        for u in range(13):
            for v in range(13):
                if min(u,v)>overlap: continue
                for r in range(1,21):
                    for w in range(1,21):
                        m=min(r,w)
                        if m>u+v+overlap: continue
                        fc=max(0,w-2*r)+max(0,2*m-w)
                        for sign,ex in enumerate((u,v)):
                            assigned=sign==int(v>u)
                            b=min(m,ex)
                            part=m if assigned else 0
                            require(b-overlap<=part<=b+2*overlap)
                            L=r if assigned and 2*abs(w-2*r)<r else 0
                            require(b-overlap-2*fc<=L<=b+2*overlap)
                            n+=1
    print("local sign comparisons",n)

def auxiliaries():
    # Test the construction at A(T)=2-3T^2, d=5.
    X,V=sp.symbols('X V')
    count=0
    for q in range(2,9):
        for e in sp.divisors(q):
            phi=sp.cyclotomic_poly(e,V)
            for s in (2,4,6):
                D=s*int(sp.totient(e))//q
                mod=sp.Poly(phi**s,V,domain=sp.QQ)
                def reduce(poly):
                    return sp.Poly(poly,V,domain=sp.QQ).rem(mod).as_expr()
                U=0
                for _ in range(s):
                    U=reduce((1-V**q)*(2-3*U**2)/5)
                mon=[(i,j) for i in range(D+1) for j in range(q)]
                cols=[]
                for i,j in mon:
                    v=sp.Poly(reduce(U**i*V**j),V)
                    cols.append([v.nth(t) for t in range(mod.degree())])
                N=sp.Matrix(cols).T.nullspace()
                require(len(N)>0)
                c=N[0]
                P=sum(z*X**i*V**j for z,(i,j) in zip(c,mon))
                require(reduce(P.subs(X,U))==0)
                F=(2-3*X**2)*(1-V**q)-5*X
                require(sp.resultant(P,F,V)!=0)
                count+=1
    print("auxiliary polynomials and nonzero resultants",count)

def splits():
    # Synthetic tuples have a prescribed power ratio, without assuming
    # matching supports. Only identities valid in that generality are tested.
    n=0
    V=sp.symbols('V')
    for q in range(2,9):
        polys=[sp.Poly(sp.cyclotomic_poly(e,V),V) for e in sp.divisors(q)]
        for a in range(1,8):
            for b in range(a+1,12):
                if gcd(a,b)>1:continue
                cells=[abs(sum(int(f.nth(j))*a**j*b**(f.degree()-j)
                               for j in range(f.degree()+1))) for f in polys]
                require(prod(cells)==b**q-a**q)
                for k in (-1,1):
                    i,j=sorted({-1,0,1}-{k})
                    for g in (4,5,12,35,125):
                        N,M=g*a**q-k,g*b**q-k
                        gi,gj=(gcd(N+h,M+h) for h in (i,j))
                        require((M-N)%(gi*gj)==0)
                        d=(M-N)//(gi*gj)
                        for c in cells:
                            require(d%(c//(gcd(gi,c)*gcd(gj,c)))==0)
                        if q==2:
                            for u in cells:
                                X,Y=F(gi,u),F(gj,u)
                                fi,fj=F(M+i,gi**2),F(M+j,gj**2)
                                require((d*X*Y+g)**2==4*g*((j-k)*fi*X**2-(i-k)*fj*Y**2))
                        n+=1
    print("synthetic cyclotomic splits",n)

if __name__=="__main__":
    constants()
    heights()
    valuations()
    auxiliaries()
    splits()
    print("all checks passed")
