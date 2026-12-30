"""Generate candidate certificates with sharper arithmetic and curvature.
This is exploratory; exact checking is separate."""
from smooth34 import *
import json
slabs=[(0,1,8192),(1,2,8192),(2,3,8192),(3,4,8192),(4,5,8192),(5,6,8192),(6,7,8192),(7,8,8192),(8,9,8192),(9,11,8192),(11,13,4096),(13,15,4096),(15,18,4096),(18,21,4096),(21,25,4096),(25,30,4096)]
out=[];w=None
for l,h,m in slabs:
 cand,w=run(l/1000,h/1000,48,N=1800,warm=w,mesh=m)
 si,li,pp,CY,CT,gs=cand
 out.append(dict(lo=l,hi=h,mesh=m,offsets=si.tolist(),slopes=li.tolist(),logpowers=pp.tolist(),CY=int(CY),CT=int(CT),gaps=[float(v) for v in gs]))
 open('data34.json','w').write(json.dumps(out))
 if max(gs)>-.00005:print("WEAK",l,h,max(gs),flush=True)
