from fractions import Fraction as F
from pathlib import Path
from functools import lru_cache
from itertools import combinations
import runpy

old=runpy.run_path(str(Path(__file__).resolve().parents[1]/'three_term_spectral_ten_maps'/'check.py'))
profiles=old['profiles']; oldloss=old['loss_bounds']; oldheight=old['H_bounds']; single_rows=old['rows']
@lru_cache(None)
def H(w):
    n,d,w=next(p for p in profiles if p[2]==w)
    return oldheight(n,d,w)[1]
@lru_cache(None)
def loss(w,e,k):
    return F(0) if e==0 else oldloss(w,e,k)[0]
tops=(F(1,2),F(17,25),F(1))
def witness(t):
    for r,a,b in [(F(1,4),F(1,20),F(1,20)),(F(1,2),F(9,50),min(F(9,50),t-F(1,2))),(F(1,4),F(1,20),F(1,20))]:
        h=(1-r-a)/999;j=(t-r-b)/999
        rows=[(1,1,r-a-b-h-j),(2,1,a),(1,2,b),(1000,1,h),(1,1000,j)]
        assert all(m>=0 for _,_,m in rows)
        assert sum(m for _,_,m in rows)==r
        assert sum(e*m for e,f,m in rows)==1
        assert sum(f*m for e,f,m in rows)==t
        assert all(min(e,f)==1 for e,f,_ in rows)
        yield rows

def audit(t,w):
    data=list(witness(t));R=[sum(m for _,_,m in d) for d in data]
    assert sum(R)==1
    ri=[sum(m for e,f,m in d if e>f) for d in data]
    # Rational-slope necessary log-radical budget for both endpoint rises, and center rises.
    assert ri[0]+ri[2]<=3*t-1 and ri[1]<=3*t-1
    slack=[]; cubic=[]
    def emit(name,price,height,rad):
        assert price>H(w)*height,(t,w,name,float(price-H(w)*height))
        slack.append((price-H(w)*height,name))
        assert 3*rad>=height,(t,w,name,rad,height)
        cubic.append(3*rad-height)
    for upper,scale in [(True,1),(False,t)]:
        for j,(k,terms) in enumerate(single_rows):
            p=sum(m*loss(w,(e if upper else f)*d,s) for i,s,d in terms for e,f,m in data[i])
            rad=sum(R[i] for i,s,d in terms)
            emit(('single',upper,j),p,k*scale,rad)
    # all six linear determinant orientations
    for i,j in combinations(range(3),2):
        for sw in (False,True):
            other=3-i-j
            price=R[other]*loss(w,1,'V')
            rad=R[other]
            for k in (i,j):
                for e,f,m in data[k]:
                    if e!=f:
                        measured=((k==i and e<f) or (k==j and e>f))!=sw
                        price+=loss(w,abs(e-f),'L' if measured else 'V')*m
                        rad+=m
            emit(('linear cross',i,j,sw),price,1+t-R[i]-R[j],rad)
    # same-position fractions X_i/Y_i and -X_i/D; included even at t=1
    # (where actual small-argument applicability would have to be checked).
    for i in range(3):
        for sw in (False,True):
            price=(1-R[i])*loss(w,1,'V' if sw else 'L')
            rad=1-R[i]
            for e,f,m in data[i]:
                if e!=f:
                    price+=loss(w,abs(e-f),'L' if sw and e>f else 'V')*m
                    rad+=m
            emit(('same position',i,sw),price,1-R[i],rad)
    # Exterior squarefree mass of S=N+M and Qminus=NM-1.
    # Qplus=NM+1 has no ordinary prime in any of the three positions.
    S=1-R[1];Q=1+t-R[0]-R[2];QP=1+t
    for sw in (False,True):
        # determinant comparing N^2/(N^2-1) to M^2/(M^2-1)
        p=S*loss(w,1,'V');rad=S
        for i in range(3):
            for e,f,m in data[i]:
                if e!=f:
                    measured=((i==1 and e<f) or (i!=1 and e>f))!=sw
                    p+=m*loss(w,(2 if i==1 else 1)*abs(e-f),'L' if measured else 'V')
                    rad+=m
        emit(('quadratic center cross',sw),p,2*(1+t)-2*R[1]-R[0]-R[2],rad)
        # determinant comparing squared endpoint ratios
        p=Q*loss(w,1,'V')+R[1]*loss(w,1,'V');rad=Q+R[1]
        for i in [0,2]:
            for e,f,m in data[i]:
                if e!=f:
                    measured=((i==0 and e>f) or (i==2 and e<f))!=sw
                    p+=m*loss(w,2*abs(e-f),'L' if measured else 'V')
                    rad+=m
        emit(('quadratic endpoint cross',sw),p,2*(1+t)-2*(R[0]+R[2]),rad)
        # (NM-1)^2 - D^2 = (N^2-1)(M^2-1)
        p=Q*loss(w,2,'L' if sw else 'V')+R[1]*loss(w,2,'V');rad=Q+R[1]
        for i in [0,2]:
            for e,f,m in data[i]:
                if e!=f:
                    p+=m*loss(w,abs(e-f),'V' if sw else 'L')
                    rad+=m
        emit(('norm minus',sw),p,2*(1+t)-2*(R[0]+R[2]),rad)
        # (NM+1)^2 - S^2 = (N^2-1)(M^2-1)
        p=(S+R[1])*loss(w,2,'V')+QP*loss(w,2,'L' if sw else 'V')
        for i in [0,2]:
            for e,f,m in data[i]:p+=m*loss(w,e+f,'V' if sw else 'L')
        rad=S+R[1]+QP+R[0]+R[2]
        emit(('norm plus',sw),p,2*(1+t),rad)
    low,name=min(slack)
    print('tau',str(t),'profile w',str(w),'checks',len(slack),
          'min spectral slack',float(low),'binding',name,'min cubic slack',float(min(cubic)))
    return low,len(slack)
total=0
for t in tops:
    data=list(witness(t))
    # Prior multiplicity integral, normalized by log of the upper center.
    E=sum(min(e*g,f*h)*m*n for rows in data for e,f,m in rows for h,g,n in rows)
    assert E<t
    print('tau',str(t),'multiplicity integral',float(E),'bound',float(t))
    for N,D,w in profiles:
        margin,count=audit(t,w)
        assert margin>F(6,10000)
        total+=count
print('exact spectral and cubic rows checked:',total)
