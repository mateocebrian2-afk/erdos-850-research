from coupled15 import *
from scipy.optimize import minimize_scalar
def lowerExtra(R,aa,f0):
    # dual: cost g = 2.5g + max(g/4-f0,0), shifted family c
    h0=(2.5*sum(aa)+R)/2
    g=np.linspace(0,10,20001)
    c=2.5*g+np.maximum(g/4-f0,0)
    # threshold from two families using continuous integral
    def cost(h):
        return sum(aa)*h-np.trapz(np.maximum(h-c,0)+np.maximum(h-c-R,0),g) - sum(np.maximum(aa-f0,0)**2)/2
    r=minimize_scalar(lambda h:-cost(h),bounds=(0,2*R),method='bounded')
    base=sum(aa)*h0-h0*h0/5-max(h0-R,0)**2/5
    return -r.fun-base,r.x
R=8.607047494230365;aa=np.array([.69538396,1.14677382,1.31568444,1.14677382,.69538396])
for f0 in np.linspace(0,1.4,15): print(f0,lowerExtra(R,aa,f0))
r=minimize_scalar(lambda f:-lowerExtra(R,aa,f)[0],bounds=(0,1.4),method='bounded')
print('BEST',r.x,lowerExtra(R,aa,r.x))
