from fractions import Fraction as F
def ln_bounds(x, n=100):
    x=F(x)
    if x<1:
        l,u=ln_bounds(1/x,n)
        return -u,-l
    z=(x-1)/(x+1)
    s=2*sum((z**(2*k+1)/F(2*k+1) for k in range(n)),F(0))
    return s,s+2*z**(2*n+1)/((2*n+1)*(1-z*z))
def ln_lo(x):return ln_bounds(x)[0]
def ln_hi(x):return ln_bounds(x)[1]
def floorq(x,den=10**9):return F(x.numerator*den//x.denominator,den)
def ceilq(x,den=10**9):return -floorq(-x,den)
def H_bounds(N,D,w):
    lo=hi=F(0); d=F(0)
    for k,I in [(1,N),(5,D)]:
        for i in range(I+1):
            l,r=F(12*i+k),F(12*i+12-k); c=F(6*(2*i+1)); C=2*i+1
            bands=[(l,r)]
            if (k,i)==(1,0):bands.append((6-w,6+w))
            for l,r in bands:
                p=F(C)*(1/c-1/r)
                lo+=p+(ln_lo(c/l)-ln_hi(r/c))/12
                hi+=p+(ln_hi(c/l)-ln_lo(r/c))/12
                d+=(F(i)+F(k,12))*(1/l-1/r)
    lo-=ln_hi(2)/6;hi-=ln_lo(2)/6
    return lo-d,hi-d,lo,hi
def loss_bounds(w,e,k):
    m=1/(6-w)-1/(6+w)
    if k=='V':return m*max(0,1-F(e,12)),m*max(0,1-F(e,12))
    s=min(w,F(6,e)); l=6-s;r=6+s
    base=(1-e)*(1/l-F(1,6))+(1+e)*(F(1,6)-1/r)
    return (base+F(e,6)*(ln_lo(6/l)-ln_hi(r/6)),base+F(e,6)*(ln_hi(6/l)-ln_lo(r/6)))
profiles=[(8,4,F(11,4)),(16,8,F(2)),(32,16,F(5,4)),(50,25,F(9,10))]
rows=[]
for i in range(3):
 for j in range(3):
  if i!=j: rows.append((1,[(i,'L',1),(j,'V',1)]))
rows += [(2,[(0,'L',1),(1,'V',2),(2,'L',1)]),(2,[(0,'V',1),(1,'L',2),(2,'V',1)]),(2,[(0,'L',2),(1,'V',1),(2,'V',2)]),(2,[(0,'V',2),(1,'V',1),(2,'L',2)])]
# 0-based row indices: 1=measure left, pole right; 4=measure right,pole left
# use actual LP row indices from the dual: 1 and 4 are endpoint pair
w=F(9,10)
Hlo,Hhi,Glo,Ghi=H_bounds(50,25,w)
print('50 H bounds',floorq(Hlo),ceilq(Hhi),'G',floorq(Glo),ceilq(Ghi))
H0=F(1906,100000)
assert Hlo>H0
assert Ghi<F(415,1000)
# exact, round up loss once at each coefficient
A={(j,i,e):ceilq(sum((loss_bounds(w,e*m,k)[1] for l,k,m in terms if l==i),F(0))) for j,(_,terms) in enumerate(rows) for i in range(3) for e in range(1,41)}
certs=[
 (3,{8:61,9:61},[F(1),F(52,100),F(1)]),
 (6,{1:1,4:1,6:66,8:51,9:51},[F(1),F(1),F(1)]),
 (9,{1:6,4:6,8:99,9:99},[F(1),F(84,100),F(1)]),
 (13,{7:140,8:68,9:68},[F(1),F(96,100),F(1)])
]
for r,u,t in certs:
 vals=[(sum((F(v)*A[j,i,e] for j,v in u.items()),F(0))+t[i]*e-max(e-r,0),i,e) for i in range(3) for e in range(1,41)]
 lam,i,e=max(vals)
 lam=ceilq(lam,10000)
 obj=sum(u[j]*rows[j][0]*H0 for j in u)+sum(t)-lam
 C=5*sum(u.values())+3*r+1 # small prime logs and left endpoint
 
 target={3:F(90,100),6:F(82,100),9:F(48,100),13:F(3,100)}[r]
 assert obj-F(C,100000)>target
 print('r',r,'lambda',lam,'worst',i,e,'beta',obj,float(obj),'C',C,'beta at T=1e5',float(obj-F(C,100000)))
# Verify balanced abstract mass at e=1 and 1000 against all profile rows.
a=F(997,2997);b=F(2,2997)
assert 3*(a+b)==1 and a+1000*b==1
for N,D,w in profiles:
 hlo,hhi,_,_=H_bounds(N,D,w)
 gaps=[]
 for deg,terms in rows:
  lhs=sum((a*loss_bounds(w,m,k)[0] for _,k,m in terms),F(0))
  gaps.append(lhs-deg*hhi)
 print('profile',N,'minimum witness slack',float(min(gaps)))
 assert min(gaps)>0
for g,i,u,theta in [
 (8,1,{8:F(103,10),9:F(103,10)},[F(111,1000),F(0),F(111,1000)]),
 (3,1,{9:F(195,10)},[F(1,6),F(0),F(151,1000)])
]:
 mx=max((sum((v*A[j,l,e] for j,v in u.items()),F(0))+theta[l]*e,l,e) for l in range(3) for e in range(1,(40 if l==i else g)+1))
 # normalize by max if >1 to compare
 obj=sum(u[j]*rows[j][0]*H0 for j in u)+sum(theta)
 assert mx[0]<1
 if g==8: assert obj-1 > (5*sum(u.values())+3*g+1)/20000
 print('position cert',g,i,'max',float(mx[0]),mx[1:],'objective',float(obj),'margin',float(obj-mx[0]))
