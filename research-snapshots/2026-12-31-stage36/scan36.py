import sys
# earlier exploration support copied locally
from explore_support36 import bound
import numpy as np
from math import log2
u=9; aa=np.array([.6,1.2,1.4,1.2,.6]); R=9.2
for H in [1,2,3,4,5,6]:
 floor=21.81+max(0,(2.5/H-.5))*sum(aa**2)/2*log2(3)
 for M in [6,12,24]:
  vals=[bound(u,R,aa,H=H,tfrac=f,mom=M,res=150) for f in [0,.25,.5,.75,1]]
  print('H',H,'M',M,'floor',floor,'upper',np.round(vals,5),'gap',max(vals)-floor,flush=True)
