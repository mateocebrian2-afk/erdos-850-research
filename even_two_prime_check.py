#!/usr/bin/env python3
"""Exact finite checks for EVEN_TWO_PRIME_MULTIPLIERS.md (Python 3)."""
def power2(n):
    return n > 0 and n & (n-1) == 0

def P(K,u,e):
    return 8*u*u*K*K+6*e*u*K+u+1

def c_ge3():
    rows=[]
    pa=[]
    for p in (3,5,7,11,13,17,19,23):
        a=1
        while p**(a+1)<4*(p+1)*(4*a+2):
            K=p**a
            t=4*a+2
            pa.append((p,a))
            while p**(t//2-a)<4*(p+1)*t:
                u=2
                while u<=(p+1)*t:
                    if p**(t//2-a)<4*u and (u+1)%K==0:
                        for e in (-1,1):
                            v=P(K,u,e)
                            assert v!=p**t
                            rows.append((p,a,t,u,e,v,p**t))
                    u*=2
                t+=2
            a+=1
    assert len(pa)==12,pa
    assert len(rows)==14,rows
    print("Uniform even-t check: (p,a,t,u,sign,P,required)")
    for r in rows: print(*r)
    for p in (3,5):
        for e in (-1,1):
            v=P(p,p-1,e)
            assert v!=p**5
            print("Uniform odd-t check:",p,e,v,p**5)

def final_cases():
    cases=[]
    for e in (-1,1):
        p,d,a=3,4,1
        cases.append(('adj a1 critical',p,d,e,8*p**(2*d)+6*e*p**d+1+p**(d-a)))
    for p in (3,5,7,11):
        for e in (-1,1):
            cases.append(('adj a2 d5',p,5,e,8*p**10+6*e*p**5+1+p**3))
    for p in (5,13,29,37):
        cases.append(('adj a2 d1',p,1,-1,8*p**3-6*p*p+p+1))
    for p in (5,13):
        cases.append(('nonadj a2 d1',p,1,0,4*p**3-p+1))
    print("Remaining power-of-two tests:")
    for row in cases:
        assert not power2(row[-1]),row
        print(*row)
    assert len(cases)==16
if __name__=='__main__':
    c_ge3()
    final_cases()
    print("All exact checks passed.")
