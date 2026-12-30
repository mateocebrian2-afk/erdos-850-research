"""Generate and diagnose generic analytic envelope parameters.
No numerical output is a proof until checked against exact rational bounds."""
import sys
sys.path.insert(0,"../libre29")
from shape15 import *
from fractions import Fraction as Q
a=np.array([.24,.93,1.47,1.72,1.47,.93,.24])
D=np.array([1.58,1.92,1.92,1.58])
Y=np.array([-.19,-.07,.07,.19])
X=np.arange(4)-1.5
B=log2(3);rho=.9999
h=np.arange(7)-3
# exact ideal horizontal max centered score
# row sizes cumulative; columns sorted ascending
def tr(score,wt):
 ix=np.argsort(score);sv=score[ix];wv=wt[ix];c=np.r_[0,np.cumsum(wv)];f=np.r_[0,np.cumsum(sv*wv)]
 return h @ np.diff(np.interp(np.r_[0,np.cumsum(a)],c,f))
CX=tr(X,D)
print('CX',CX)
def upper2(R,T,F=None,M=48,N=600,ret=False):
 A=(R-B*T/2)/15
 x=np.repeat(X,N)
 y=np.concatenate([((np.arange(N)+.5)/N-.5)*d+s for d,s in zip(D,Y)])
 wt=np.repeat(D/N,N)
 if F is None:F=max(abs(T*X+15*Y)+15*D/2)/2
 z=(T*x+15*y)/(2*F)
 V=np.array([np.cos(i*np.arccos(np.clip(z,-1,1))) for i in range(1,M+1)])
 c=np.array([rho**i/(ln2*i) for i in range(1,M+1)])
 basic=h[:,None]*(B*y-A*x)
 def obj(param):
  s=np.r_[param[:6],0];lam=param[6:].reshape(7,M)
  point=basic+s[:,None]+lam@V
  active=point.argmax(axis=0)
  f=point[active,np.arange(len(y))]@wt-a@s+(lam**2/(4*c)).sum()
  gs=np.bincount(active,weights=wt,minlength=7)-a
  gl=np.array([V[:,active==i]@wt[active==i] for i in range(7)])+lam/(2*c)
  return f,np.r_[gs[:6],gl.ravel()]
 rs=minimize(obj,np.zeros(6+7*M),jac=True,method='L-BFGS-B',options={'ftol':1e-12,'gtol':1e-6,'maxiter':800,'maxls':50})
 fac=.5*sum(a*a*(np.log2(F/a)+1.5/ln2))
 s=np.r_[rs.x[:6],0];lam=rs.x[6:].reshape(7,M)
 C=np.max(np.sum(abs(lam)*(np.arange(1,M+1)**2*(np.arange(1,M+1)**2-1)/3),axis=1))
 return CX*A+rs.fun+fac+3*7*1.03*B,(F,rs.fun,fac,C,s,lam)
if __name__=='__main__':
 for R in [11.69,11.725]:
  for T in [0,.03,.08,.2,.4,.4775]:
   for M in [20,32,48]:
    up,(F,_,_,C,s,lam)=upper2(R,T,M=M,N=600)
    gap=up-(71.1041+1.209*(R-11.69))
    print(R,T,M,up,gap,'C_y',C*(15/(2*F))**2,'C_T',C*(1.5/(2*F))**2,'s',s if T==0 and M==48 else '',flush=True)
