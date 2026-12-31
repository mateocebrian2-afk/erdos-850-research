"""Finite charts from the proved inequalities; additional inverse-binomial
screen with exact finite coefficient checks (not yet a Lean theorem)."""
from math import gcd,comb
import csv
L=[]
for u in range(3,16,2):
    for b in range(6,84,6):
        for g in range(5,b+1):
            if b%g==0 and gcd(g,6)==1 and (g-1)*u*(b+1)<1000 and u-1<=b:
                L.append((u,b,g))
assert L==[(3,30,5),(3,42,7),(3,60,5),(5,30,5),(7,30,5)]
print("Five charts:",L)
rows=[]
checks=set()
for u,b,g in L:
    B=b//g
    for D in range(u*(b+1)+1,(1000+u*(b+1)-1)//g+1):
        if gcd(D,6)!=1 or gcd(D,B)!=1:continue
        d=g*D
        k=min(b,2*(d//(2*b)))
        assert k>=2 and k%2==0 and k<=30 and k*b<=d
        checks.add((u,k))
        # Infinite-form identity is not assumed by the executable:
        # exact coefficient convolution checks truncated inverse.
        coef=[(-1)**j*comb(u+j-1,j) for j in range(k)]
        for n in range(k):
            coefficient=sum(comb(u,i)*coef[n-i] for i in range(min(n,u)+1))
            assert coefficient==(1 if n==0 else 0)
        # For U<=p and p>9.7e14, each coefficient times U^j
        # is below P/2 for all j<=k-1<b.
        assert all(2*abs(x)<970000000000000 for x in coef)
        eliminated=(d-b*u<k*b)
        rows.append((u,b,g,B,D,d,k,d-b*u,k*b,"P_TAIL_EXCLUDED" if eliminated else "SURVIVES"))
assert len(rows)==104
survivors=[r for r in rows if r[-1]=="SURVIVES"]
assert len(survivors)==21
with open("finite_charts66.csv","w",newline="") as f:
    w=csv.writer(f)
    w.writerow(["u","b","g","B","D","d","inverse_depth_k","d_minus_bu","kb","status"])
    w.writerows(rows)
print("D choices before p-tail:",len(rows))
print("Ancillary p-tail coefficient certificates:",len(checks))
print("p-tail arithmetic exclusions:",len(rows)-len(survivors))
for u,b,g in L:
    Ds=[r[4] for r in survivors if r[:3]==(u,b,g)]
    print((u,b,g),Ds)
print("The 21 stage-p-tail survivors are not a proof of nonexistence.")
