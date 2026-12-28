"""Arithmetic of the reduction. Proposition 4 itself is an external input."""
from spectral import Q, ln, L2, compute
from credit import gains, small_credits

def show(label,x):
    n=(10**10*x).__ceil__()
    print(label,"<=",f"{n//10**10}.{n%10**10:010d}")

pre,G,H,L1,V2=compute()
J0,Jp=gains(False),gains(True)
Kav=pre-(J0+Jp)/2
show("K+J/2",Kav)
assert Kav<Q('.6415')
assert H>Q('.0190670439')
a,b=Q('5.1'),Q('6.9')
m=1/a-1/b
A,B=Q('.04707971'),Q('.04300852')
def V(e):
    return m*max(0,1-Q(e,12))
def L(e):
    if e<=6:
        return e*L1-(e-1)*m
    return Q(e,6)*ln(Q(e*e,e*e-1))
def debit(w):
    return Q('.0037')*(w-1) if w<12 else Q('.0395')

for w in range(1,13):
    assert (L(w)+V(w))/2+debit(w)<=A
    assert (V(2*w)+L(2*w))/2+debit(w)<=B
print("Ordinary primes passed for both positions through 12.")
S=small_credits()
def measured(p,e):
    if p==2:
        if e==1:
            return G+m-S[2,1]
        if e<=3:
            return e*G-S[2,e]
        return 3*G-S[2,'+']
    if e==1:
        return G+m/2-S[3,1]
    return Q(3,2)*G-S[3,'+']

for p in (2,3):
    for center in (True,False):
        results=[]
        # w is the center exponent or the largest outer exponent.
        for w in range(2 if p==2 and not center else 1,25):
            outer_pair=(p==2 and not center)
            e=2*w if center else w+int(outer_pair)
            base=Q(3,2) if p==3 else (1 if center else 2)
            price=(measured(p,e)+m*max(0,base-Q(e,12)))/2
            baseline=B if center else A*(1+int(outer_pair))
            results.append(price+debit(w)-baseline)
        worst=max(results)
        assert worst>0
        cost=worst*ln(p)/L2
        show(str(p)+(" center" if center else " outer"),cost)
        assert cost<(Q('.1971') if p==2 else Q('.195'))
# The full cost is scaled by log(2). The LHS uses the lower bound H.
Hlo=Q('.0190670439')
assert 2*Hlo*Q('3.70')-2*A-B>Q('.003928')
assert 2*Hlo>Q('.038')
assert 2*Hlo*Q(2,2**76)/L2 < Q('.001')
assert Q('.6415')/L2+Q('.1971')+Q('.195')+Q('.001')<Q('1.319')
assert Q('3.70')*187+(Q('1.319')-Q('.003928')*187)/Q('.038')<708
print("All directed comparisons passed. Spectral input not checked.")
