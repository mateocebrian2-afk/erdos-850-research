"""Canonical endpoint squareclasses of a Pell sequence.

For a fixed d>1 squarefree, all odd indices share the squarefree parts
of T_1-1 and T_1+1; all even indices give (sf(2d),2).
This is a parity-of-index classification, independent of height.
"""
from math import gcd,isqrt,prod
import verify_smaller as v

def match(n,f):
    return n%f==0 and isqrt(n//f)**2==n//f

def allowable_indices(d,F0,F2,unit):
    """Return possible parity of k (0 even, 1 odd) for given endpoint F."""
    T,U=unit
    odd=match(T-1,F0) and match(T+1,F2)
    even=(F0==2*d//gcd(d,2)**2 and F2==2)
    return ({1} if odd else set())|({0} if even else set())

def check(S,F,limit=1500,k=None):
    d=F[0]*F[2]//gcd(F[0],F[2])**2
    if d==1:return "square_pair"
    unit=v.fundamental(d,limit)
    if unit is None:return "budget"
    D=allowable_indices(d,F[0],F[2],unit)
    if not D:return "exclude"
    if k is not None and k%2 not in D:return "exclude"
    return "possible"
