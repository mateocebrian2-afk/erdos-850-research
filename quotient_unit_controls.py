"""Finite controls for the nondegenerate six-term quotient identity.

These checks do not prove the uniform bound or test the Subspace Theorem.
"""
from fractions import Fraction
from itertools import combinations

def check(x,y):
    r,s,t=(Fraction(y+i,x+i) for i in range(3))
    positive=(2*r*t,2*s)
    negative=(r*s,s*t,r,t)
    assert sum(positive)==sum(negative)
    # A proper zero subsum must use one of the positives; taking its
    # complement if needed, test the smaller one.
    found=any(sum(vals)==positive[1]
              for k in range(1,5)
              for vals in combinations(negative,k))
    assert found == (r==2 or t==2)
    if found:
        assert (y-x)%(x+1)!=0
    return found

if __name__=="__main__":
    total=degenerate=0
    for y in range(2,301):
        for x in range(1,y):
            total+=1
            degenerate+=check(x,y)
    print("pairs",total,"degenerate",degenerate,"all assertions passed")
