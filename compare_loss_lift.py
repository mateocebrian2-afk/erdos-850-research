"""Compare the residue lists in both coordinates, including the unused one."""
from collections import Counter
import loss_lift as primary
import audit_loss_lift as audit

if not __debug__:
    raise RuntimeError("Enable assertions")

counts=Counter()
for h,i,j,a,b,w,good in primary.tuples():
    T,R=h*i,h*j
    if max(T//2,b+R)>=100:
        continue
    for p in good:
        for left in (True,False):
            xs=sorted(primary.residues(h,i,j,b,w,p,left))
            ys=sorted(audit.recover(T,R,h,b,w,p,left))
            assert xs==ys,(h,i,j,a,b,p,left)
            counts["lists"]+=1
            counts["roots"]+=len(xs)
            if h%p==0:
                counts["prime divides h"]+=1
            if w%(p*p)==0:
                counts["prime square divides W"]+=1
for key in sorted(counts):
    print(key,counts[key])
