"""Finite audit by degree, checking both distances and every integer root."""
from flint import fmpz
from audit_cross import rows

if not __debug__:
    raise RuntimeError("Enable assertions")


def check(bits,first,last):
    count=intervals=tests=hits=0
    limit=1<<bits
    powers=[3**b for b in range(bits)]
    for p,r,top in rows(bits,first,last):
        count+=1
        z=fmpz(r)
        for b in range(1,top+1):
            if powers[b]>=3*r:
                break
            intervals+=1
            floor=int(z.root(b))
            assert floor**b<=r<(floor+1)**b
            for q in range(max(3,(floor-6)|1),floor+7,2):
                if q==p or (r-1)%q:
                    continue
                u=q**b
                gap=abs(r-u)
                if gap<2 or u>=limit or u>=3*r or r>=3*u:
                    continue
                tests+=1
                for d in (1,2):
                    x_j,rem=divmod(d*(u-1),gap)
                    if rem or x_j%p:
                        continue
                    x_i,rem=divmod(d*(r-1),gap)
                    if not rem and x_i%q==0:
                        print('unresolved',p,r,q,b,d)
                        hits+=1
    print('bits',bits,'rows',count,'root intervals',intervals,'tests',tests,'survivors',hits,flush=True)
    assert hits==0


if __name__=='__main__':
    check(609,29,608)
    check(2500,0,2499)
