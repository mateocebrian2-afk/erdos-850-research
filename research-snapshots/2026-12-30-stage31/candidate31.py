"""Exploratory candidate profile. Not a finite certificate."""
import sys
sys.path.insert(0,"../libre29")
from coupled15 import *
a=np.array([.24,.93,1.47,1.72,1.47,.93,.24])
D=np.array([1.58,1.92,1.92,1.58])
Y=np.array([-.19,-.07,.07,.19])
cols=np.arange(4)-1.5
def bbonus(R):
    lo,hi=.79,1.07
    d=hi-lo
    h=(2.5*7+R+d)/2
    cap=(h-d)**2/5+(h-R)**2/5+2*d*(lo+hi)
    rs=sum((np.maximum(a-lo,0)**2-np.maximum(a-hi,0)**2)/2)
    baseh=(2.5*7+R)/2
    return 7*h-cap-rs-(7*baseh-baseh**2/5-(baseh-R)**2/5)
for R in [11.69,11.725]:
    lo=lowcoupled(R,a,cols,D,Y,res=1200)+bbonus(R)
    for T in (0,.125,.5,1):
        up=upper(R,a,cols,D,Y,T,mom=48,res=600)
        print(R,T,lo,up,up-lo,flush=True)
