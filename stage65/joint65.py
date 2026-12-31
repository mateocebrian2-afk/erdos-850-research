"""Exact joining of the inverse p/q projectors.

The p and q inputs must be certified prime before treating a passing
modular certificate as a proof. This module does not claim feasibility
of huge arithmetic or exhaustiveness on the original family.
"""
from math import gcd
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"stage63"))
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"stage64"))
from reconstruct63 import shift_candidate
from reconstruct64 import project_q

def val(l,n):
    assert l>1 and n>0
    v=0
    while n%l==0:n//=l;v+=1
    return v

def recovered_tuple(a,b,J,D):
    E=a*D-J
    if E<=0 or b<=0:return None
    B=gcd(b,E)
    g=b//B
    c=E//B
    d=g*D
    if not (c>0 and d>0 and gcd(c,d)==1 and gcd(B,D)==1):
        return None
    assert b==g*B and d==g*D and J+c*B==a*D
    return B,g,c,d

def det_mod(p,a,b,D,J,m):
    return (pow(2,a*D,m)*pow(p,b*D,m)-pow(2,J,m))%m

def Ymod(p,c,d,m):
    return pow(2,c,m)*pow(p,d,m)%m

def Mmod(q,t,u,m):
    return pow(3,t,m)*pow(q,u,m)%m

def joint_checks(p,q,a,b,c,d,t,u,B,D,J):
    """The six signs/divisibilities of JointCertificate65.jointIff65.
    Requires p,q prime >=5,11, B even >0,<q; c>=3,t,u>0 and
    normalized determinant relations. No full-size Y or M is built."""
    assert p>=5 and q>=11 and 0<B<q and B%2==0 and c>=3 and t>0 and u>0
    assert J+c*B==a*D and d*B==b*D
    if Ymod(p,c,d,q)!=q-1:return False
    if Ymod(p,c,d,3)!=2:return False
    P=p**d
    if Mmod(q,t,u,P)!=1%P:return False
    Q2=2**c
    if Mmod(q,t,u,Q2)!=1:return False
    if det_mod(p,a,b,D,J,q**u)!=0:return False
    if det_mod(p,a,b,D,J,3**(t+val(3,B)))!=0:return False
    return True

def join_projectors(p,a,b,prime_check):
    """One exact route. prime_check must be a certified primality check
    supplied by the caller; a positive result only has that assurance.
    Returning None is an exclusion under the inherited assumptions."""
    if not (p>10**8 and a>=5 and b>=6 and b%6==0 and gcd(a,b)==1 and prime_check(p)):
        return None
    X=2**a*p**b
    if (X+1)%3:return None
    q=(X+1)//3
    if not prime_check(q):return None
    ts=shift_candidate(p,a,b)
    if ts is None:return None
    t,u=ts
    jd=project_q(q)
    if jd is None:return None
    J,D=jd
    tup=recovered_tuple(a,b,J,D)
    if tup is None:return None
    B,g,c,d=tup
    if not (B%6==0 and gcd(D,6)==1 and gcd(J,6)==1 and c>=3 and c<a and
            d>(u+2)*b and gcd(d,u)==1 and gcd(b,d)==g and B<q and
            (b*c+a*d+c+d)**3<q and val(2,t-u)+2==c):
        return None
    # Independently recovered shifts must match exact determinant valuations.
    if det_mod(p,a,b,D,J,q**u)!=0 or det_mod(p,a,b,D,J,q**(u+1))==0:return None
    n3=t+val(3,B)
    if det_mod(p,a,b,D,J,3**n3)!=0 or det_mod(p,a,b,D,J,3**(n3+1))==0:return None
    if not joint_checks(p,q,a,b,c,d,t,u,B,D,J):return None
    # After the certificate, the actual right equation follows mathematically.
    return {"p":p,"q":q,"a":a,"b":b,"c":c,"d":d,"t":t,"u":u,"B":B,"D":D,"J":J}

def audit():
    import random
    rng=random.Random(65)
    recover=vals=certificates=true_checks=false_checks=0
    for _ in range(12000):
        p=rng.choice((5,7,11,13,17,19,23,29))
        b=rng.choice((6,12,18,24))
        c=rng.randrange(3,10)
        d=rng.randrange(1,10)*2+1
        if gcd(c,d)!=1 or gcd(d,6)!=1:continue
        g=gcd(b,d);B=b//g;D=d//g
        a=rng.randrange((c*B)//D+1,(c*B)//D+20)
        J=a*D-c*B
        assert J>0 and B%6==0 and gcd(D,6)==1
        assert recovered_tuple(a,b,J,D)==(B,g,c,d)
        recover+=1
        X=2**a*p**b;Y=2**c*p**d;Delta=X**D-2**J
        assert Delta==2**J*(Y**B-1)>0
        for l in (3,5,7,11,13,17,19,23,29,31,37,41,43):
            if (Y+1)%l==0:
                assert val(l,Delta)==val(l,Y+1)+val(l,B)
                vals+=1
            if l>=11 and B<l and Y%3==2 and (Y+1)%l==0:
                t,u=val(3,Y+1),val(l,Y+1)
                for tt,uu in ((t,u),(t+1,u),(t,u+1)):
                    got=joint_checks(p,l,a,b,c,d,tt,uu,B,D,J)
                    expected=(Y+1==3**tt*l**uu)
                    assert got==expected
                    certificates+=1
                    true_checks+=got
                    false_checks+=not got
    # Populate genuine positive right-equation instances with small artificial
    # parameters and normalized identity; these are not Family850 tuples.
    artificial=0
    for p in (5,7,11,13,17,19,23,29,31,37,41,43):
        for c in range(3,10):
            d=1;Y=2**c*p
            if (Y+1)%3:continue
            t=val(3,Y+1)
            for q in (11,13,17,19,23,29,31,37,41,43,47,53,59,61,71,73,79,83,89,97):
                if (Y+1)%q:continue
                u=val(q,Y+1)
                if Y+1!=3**t*q**u:continue
                for B in (2,6):
                    b=B;D=1;a=c*B+1;J=1
                    assert recovered_tuple(a,b,J,D)==(B,1,c,d)
                    assert joint_checks(p,q,a,b,c,d,t,u,B,D,J)
                    assert not joint_checks(p,q,a,b,c,d,t+1,u,B,D,J)
                    assert not joint_checks(p,q,a,b,c,d,t,u+1,B,D,J)
                    artificial+=1
    print(f"PASS: {artificial} additional artificial positive certificates and {2*artificial} mutated negatives.")
    # Explicit artificial positive case, with B even; no left equation
    # or actual Family850 membership asserted.
    p,q,a,b,c,d,t,u,B,D,J=7,19,7,2,3,1,1,1,2,1,1
    assert joint_checks(p,q,a,b,c,d,t,u,B,D,J)
    print(f"PASS: {recover} synthetic normalized gcd reconstructions, {vals} exact odd-prime determinant valuation checks.")
    print(f"PASS: {certificates} synthetic joint certificate comparisons ({true_checks} true, {false_checks} false), plus one explicit artificial positive case.")
    print("No genuine inverse-family solution or global search asserted.")

if __name__=="__main__":
    audit()
