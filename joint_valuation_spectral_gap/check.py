from fractions import Fraction as F
from pathlib import Path
import runpy
from itertools import product

# Reuse the exact directed log/loss bounds of PR 263, not floating output.
p = Path(__file__).resolve().parents[1] / 'three_term_spectral_ten_maps' / 'check.py'
old = runpy.run_path(str(p))
loss = old['loss_bounds']
w=F(9,10)
for e,k,b in [(1,'L',F(473,10000)),(1,'V',F(469,10000)),
              (2,'L',F(434,10000)),(2,'V',F(427,10000)),
              (13,'L',F(129,10000))]:
    lo,hi=loss(w,e,k)
    assert hi < b
    print(k,e,'certified upper',b)
assert loss(w,13,'V')[1]==0
H=F(1906,100000)
L1=F(473,10000); V1=F(469,10000)
L2=F(434,10000); V2=F(427,10000)
L13=F(129,10000)
assert 22*V1+10*(L2+V2) < F(1893,1000)
assert 22*L2+20*V1 < F(1893,1000)
assert 2*42*H==F(160104,100000)
assert 2*42*H-F(210,20000)>F(1893,1000)*F(84,100)
assert 6*H==F(11436,100000)
assert 4*H==F(7624,100000)
assert 2*V1==F(938,10000)
assert 2*(L1+V1)==F(1884,10000)
assert 6*V1==F(2814,10000)
assert 6*V1-4*H-2*V1==F(11136,100000)
assert 2*L13==F(258,10000)
# Exact asymptotic ratio thresholds with finite fee 31.
for tau,target in [(F(9,10),F(15,100)),(F(3,4),F(6,100))]:
    margin=6*H*(1+tau)+(4*V1-4*H)*F(84,100)-6*V1-F(31,100000)
    assert margin>2*(L1+V1)*target
    print('tau',tau,'changed radical coefficient >',target,'margin:',margin)
margin=6*H*(1+F(9,10))+(4*V1-4*H)*F(84,100)-6*V1-F(31,100000)-2*L13*(6-2*F(84,100))/13
assert margin>2*(L1+V1)*F(1,10)
print('low-change radical > 1/10; margin:',margin)
# Independent exhaustive controls for repeated-prime arithmetic.
n=0
for e0,e1,f0,f1 in product(range(1,33),repeat=4):
    if min(e0,e1)!=1 or min(f0,f1)!=1: continue
    a,b=min(e0,f0),min(e1,f1)
    assert min(e0+f1,e1+f0)==a+b
    assert a+b-2<=max(a,b)-1
    n+=1
print('two-adic pattern controls:',n)
n=0
for e,f,r in product(range(1,41),repeat=3):
    assert max(0,e-r)<=min(e,f)-1+max(0,e-f-(r-1))
    n+=1
print('pointwise tail controls:',n)
