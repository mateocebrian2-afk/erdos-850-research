"""Directed arithmetic for the gains in §§14–16, Hexagon 2612.04228v2.
The weighted spectral inequality itself is an external assumption.
"""
from spectral import Q, ln, pol, prime_powers
from math import comb

def gains(positive,N=50,D=25):
    # For J+ take positive=True and for J0 take positive=False.
    # Sections 15 and 16. Sum a disjoint union for each p,k,i separately.
    total=Q(0)
    powers=list(prime_powers(12*N+11))
    for k,n in [(1,N),(5,D)]:
        for i in range(n+1):
            P=pol(k,i)
            starts,ends=12*i+k,12*i+12-k
            unions={}
            for q,p in powers:
                if p<5 or (positive and q<=2*i+1):
                    continue
                for l in (1,5):
                    a=max(starts,l*q)
                    b=min(ends,(12-l)*q)
                    if a>=b:
                        continue
                    for e in (+1,-1):
                        if (l*q-e*k)%12:
                            continue
                        x={12*j+k:t%p for j,t in enumerate(P) if t%p}
                        y={12*j+e*l*q:t%p for j,t in enumerate(P[::-1]) if t%p}
                        if x==y:
                            assert (k,i)!=(1,0)
                            unions.setdefault(p,[]).append((a,b))
            for p,pairs in unions.items():
                last=0
                for a,b in sorted(pairs):
                    a=max(a,last)
                    if b>a:
                        total+=(Q(1,a)-Q(1,b))*ln(p,-1)
                        last=b
    return total

def valuation(n,p):
    if n==0:
        return float('inf') # exact sentinel, never used in a finite sum
    v=0
    while n%p==0:
        n//=p
        v+=1
    return v

def small_credits(N=50,D=25):
    """Key (p,e) for S_p(e), (p,'+') for S_p^+ in §14."""
    S={(2,1):Q(0),(2,2):Q(0),(2,3):Q(0),(2,'+'):Q(0),
       (3,1):Q(0),(3,'+'):Q(0)}
    for k,n in [(1,N),(5,D)]:
        for i in range(n+1):
            P=pol(k,i)
            # [X^j] P(1+X) and [X^j] P*(1+X).
            pair=[(sum(c*comb(r,j) for r,c in enumerate(P)),
                   sum(c*comb(i-r,j) for r,c in enumerate(P)))
                  for j in range(i+1)]
            C=2*i+1
            F=[sum(c*(comb(12*r+k,j)-comb(12*(i-r),j))
                   for r,c in enumerate(P)) for j in range(C+i+2)]
            assert F[:C]==[0]*C and F[C]!=0 # check also (5) of §10
            mass=Q(1,12*i+k)-Q(1,12*i+12-k)
            # Omit the extra mass of the order-two band since all s vanish at i=0.
            for p,b in [(2,2),(3,1)]:
                t=[min(valuation(x,p),valuation(y,p)) for x,y in pair]
                assert min(t)==0
                vals=[min(v+j*e for j,v in enumerate(t)) for e in range(1,2*b+1)]
                Dp=min([(i+2)*b]+[valuation(x,p)+j*b for j,x in enumerate(F[C:])])
                plus=min(vals[-1],i*b+Dp)
                assert i or (plus==0 and max(vals)==0)
                for e,v in enumerate(vals[:-1],1):
                    S[p,e]+=v*mass
                S[p,'+']+=plus*mass
    return S
