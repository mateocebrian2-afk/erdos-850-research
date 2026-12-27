"""Exact finite checks for the two notes. Python 3 + SymPy. No prime search."""
from fractions import Fraction as F
from math import gcd
from itertools import product
import sympy as s

def check(ok):
    if not ok:
        raise ArithmeticError('failed check')

w,c,u,v,z,t=s.symbols('w c u v z t')

def pade(q,A):
    f=1-(1-w)**q
    r=s.expand(f+c*f**3+2*c**2*f**5)
    m=s.Matrix([[r.coeff(w,j-i) for i in range(4)] for j in range(4,7)])
    Q=sum((-1)**i*m[:,[j for j in range(4) if j!=i]].det()*w**i for i in range(4))
    Q=s.Poly(Q,w).primitive()[1].as_expr().expand()
    P=sum(s.expand(Q*r).coeff(w,i)*w**i for i in range(4)).expand()
    sizes=[]
    for T in (P,Q):
        H=s.Poly(T,w,c,domain=s.ZZ)
        check(H.degree(w)<=3 and H.degree(c)<=4)
        sizes.append(sum(abs(y)*2**(i+j) for (i,j),y in H.terms()))
    check(max(sizes)<2**A and s.rem(P-Q*r,w**7,w)==0)
    # Strict sign of the residual throughout 0<w<2 and c<-2.
    R=s.Poly(s.cancel((P*Q-f*(Q**2+c*P**2))/w**7),w,c,domain=s.ZZ)
    check(R.degree(w)<=q-1)
    H=s.Poly(sum(y*(2*t)**i*(1+t)**(q-1-i)*(-2-z)**j
                 for (i,j),y in R.terms()),t,z,domain=s.ZZ)
    check(min(H.coeffs())>0 and H.coeff_monomial(1)>0)
    print("q",q,"sizes",sizes,"positive coefficients",len(H.coeffs()),"min",min(H.coeffs()),"constant",H.coeff_monomial(1))
    return [s.Poly(T,w,c).terms() for T in (P,Q)]

def constants():
    check(2**2*3**2*5*7==4*315 and 315>2**8)
    check(2*18**3>2**12)
    # Use M >= 2^(8H), Z <= M^(1/H).
    for q,A,a,H in cases:
        # (M-1)/(M+1) >= 15/16, g <= 2 sqrt Z, m <= 16M/15.
        check((F(15,16)*2**a/q)**q>=F(16,15)*2)
        err=F(1,H)
        gamma=F(8-q,14*q)-(F(1,2)+F(1,2*q)+F(23,14)+F(7,2)+(a+1+F(A+7,7)-6)/8)*err
        goal=F(1,128) if q<=4 else F(1,512)
        check(gamma>goal)
        eps=err/8
        if q%2:
            check((1-err-eps)/2-4*err-F(1,q)-4*eps>goal)
        elif q==4:
            check(F(1,32)-eps>goal)
        else:
            delta=F(1,4)-F(9,8)*err-2*eps-F(7,40)
            check(delta>0 and delta**2>(1+eps)*(6*eps+2*err)/2)
            cap=F(1,7)+(F(23,14)+F(A+7,56))*err
            check(F(7,40)-cap-4*err-3*eps>goal)
        print("q",q,"linear lower exponent",gamma,"target",goal)

def samples(q,polys):
    total=0
    for b in range(2,10):
        for a in range(1,b):
            if gcd(a,b)>1: continue
            for g in (3,4,6,9,10,14):
                n,m=g*a**q,g*b**q
                for ti,tj in ((1,2),(-2,-1)):
                    def data(t):
                        X,Y=n+t,m+t
                        gh=gcd(X,Y)
                        return gh, Y//gcd(Y,X*X), gh//gcd(gh,Y//gh)
                    rows=[data(ti),data(tj)]
                    d=(m-n)//(rows[0][0]*rows[1][0])
                    W=d*d*rows[0][2]*rows[1][2]
                    Z=rows[0][1]*rows[1][1]
                    check(W*(m+ti)*(m+tj)==Z*(m-n)**2)
                    for h,sign in product((0,1),(-1,1) if q%2==0 else (-1,)):
                        gh,_,_=rows[h]
                        gr,fr,cr=rows[1-h]
                        C=b+sign*a
                        D=(-ti if h==0 else tj)*fr
                        U=F(d*cr*gh,D*gr)
                        f=F(m-n,m)
                        check(U==f*(1-F(2*Z,W)*U**2))
                        def scaled(terms):
                            return sum(int(y)*C**i*b**(3-i)*(-2*Z)**j*W**(4-j)
                                       for (i,j),y in terms)
                        P,Q=map(scaled,polys)
                        J=W**3*D**3*(d*cr*gh*Q-D*gr*P)
                        check(J and J%gcd(gh,C)**7==0)
                        total+=1
    print("q",q,"synthetic divisibility and nonvanishing tests",total)

def pairs():
    # Crude constants in PAIRS.md, with log 2 < 7/10, sqrt 3 < 7/4.
    K=F(7,5)*30**6*3**4*F(7,4)
    for factor,limit in [(4,2*10**11),(12,14*10**12),(168,2*10**14)]:
        check(K*factor*(1 if factor==4 else 4*F(17,10)*4)<4*F(9,10)*limit)
    check(1024**100<2**(800*9))
    check(F(19,40)-F(39,100)>F(1,100)+F(2,800))
    check(1-F(1,100)-F(2,800)-100*(F(1,200)+F(1,800))>F(1,100)+F(2,800))
    for L in range(4,81):
        d=2*(L//4)+max(0,L%4-2)
        best=max(a+b for a in range(1,L//4+1) for b in range(a,(L-a)//3+1))
        check(best==d)
    print("pair constants and optimal counting through 80")

if __name__=="__main__":
    cases=[(3,27,3,100),(4,32,3,100),(5,33,4,160),(6,39,4,300)]
    check(s.rem(u-v-c*v**3-2*c**2*v**5-c**3*v**3*u**2*(u**2+2*u*v+2*v**2),
                u-v*(1+c*u**2),u)==0)
    constants()
    for q,A,_,_ in cases:
        samples(q,pade(q,A))
    pairs()
