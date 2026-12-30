from shape15 import *
def coupled3(R,aa,cols,hgt,Y,res=250,details=False):
    W=len(aa);p=3
    x=np.repeat(cols,res)
    y=np.concatenate([((np.arange(res)+.5)/res-.5)*D+s for D,s in zip(hgt,Y)])
    weights=np.repeat(np.array(hgt)/res,res)
    r=np.repeat([round(c-min(cols))%3 for c in cols],res)
    h=np.arange(W)-(W-1)/2
    # min P over all assignments with row quotas
    ix=np.argsort(y);sv=y[ix];wv=weights[ix];f=np.r_[0,np.cumsum(sv*wv)]
    tr=h@np.diff(np.interp(np.r_[0,np.cumsum(aa)],np.r_[0,np.cumsum(wv)],f))
    # min P = -tr for symmetric aa
    pmin=-tr
    c=p/(2*(p-1))
    basic=h[:,None]*y
    def obj(param):
        s=np.r_[param[:W-1],0.]
        lam=param[W-1:].reshape(W,p)
        points=basic+s[:,None]+lam[:,r]
        active=points.argmin(axis=0)
        vals=points[active,np.arange(len(y))]@weights-aa@s-(lam*lam/(4*c)).sum()
        gs=np.bincount(active,weights=weights,minlength=W)-aa
        gl=np.bincount(active*p+r,weights=weights,minlength=W*p).reshape(W,p)-lam/(2*c)
        return -vals,-np.r_[gs[:-1],gl.ravel()]
    rs=minimize(obj,np.zeros(W-1+W*p),jac=True,method='L-BFGS-B',options={'ftol':1e-12,'gtol':1e-6,'maxiter':600,'maxls':50})
    bonus=(-rs.fun-pmin-sum(aa**2)/(2*(p-1)))*log2(p)
    if details:return bonus,rs.x,pmin
    return bonus
def independent3(aa,cols,D):
    W=len(aa);p=3;d={}
    for x,h in zip(cols,D):d[round(x-min(cols))%p]=d.get(round(x-min(cols))%p,0)+h
    C=np.array(list(d.values()));k=len(C)
    sq=sum(aa**2)/k+sum((C-W/k)**2)/W
    return (p*sq-sum(aa**2))/(2*(p-1))*log2(p)
def lowcoupled(R,aa,cols,D,Y,s=4,res=120):
    return low(R,aa,cols,D,s)-independent3(aa,cols,D)+coupled3(R,aa,cols,D,Y,res=res)
if __name__=='__main__':
 R=8.557216980439954;a=np.array([.70094549,1.14835093,1.30140717,1.14835093,.70094549]);D=np.array([1.19465024,1.30534976,1.30534976,1.19465024]);Y=np.array([-.11886739,-.03973534,.03973534,.11886739]);cols=np.arange(4)-1.5
 print('ind3',independent3(a,cols,D),'coupled3',coupled3(R,a,cols,D,Y,details=True),'low',lowcoupled(R,a,cols,D,Y),'gap',upper(R,a,cols,D,Y,0,mom=30,res=250)-lowcoupled(R,a,cols,D,Y),flush=True)
 def unpack(x):
    R,a,b,d,y,z=x;return R,np.array([a,b,5-2*(a+b),b,a]),np.array([d,2.5-d,2.5-d,d]),np.array([y,z,-z,-y])
 def score(x):
    R,a,D,Y=unpack(x)
    if min(a)<.03 or min(D)<.03 or R<1 or R>30 or np.max(abs(Y))>2:return 10000
    return max(upper(R,a,cols,D,Y,T,mom=10,res=85) for T in (0,.5,1))-lowcoupled(R,a,cols,D,Y,res=110)
 x0=np.r_[R,a[:2],D[0],Y[:2]]
 rr=minimize(score,x0,method='Nelder-Mead',options={'maxiter':260,'xatol':.0002,'fatol':.0001})
 R,a,D,Y=unpack(rr.x)
 vals=[upper(R,a,cols,D,Y,T,mom=30,res=220) for T in np.linspace(0,1,7)]
 lo=lowcoupled(R,a,cols,D,Y,res=300)
 print('OPT',rr.fun,R,a,D,Y,'gap',max(vals)-lo,'lower',lo,'upper',vals,'3coupled',coupled3(R,a,cols,D,Y,details=True),flush=True)
