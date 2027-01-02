from itertools import product
for c,A,B in product(range(1,5), (1,4),(1,4)):
    x,y=c*A%5,c*B%5
    if x in (3,4) and y in (3,4): assert x==y
for c,d in product((1,3,5),repeat=2):
    if (pow(5,d,7)-pow(3,c,7))%7==2:
        assert pow(5,d,9)!=2
assert 3**2-1==8 and 3**4-1==80
assert (3**5-1)//2==121 and (3**5+1)//4==61
def isprime(n): return n>1 and all(n%d for d in range(2,int(n**0.5)+1))
assert isprime(13121) and isprime(1249)
assert (17*17+1)//2==5*29
T,U=1,0
history=[]
for n in range(1,201):
    oldT,oldU=T,U
    T,U=2*T+3*U,T+2*U
    assert T*T-3*U*U==1 and T%3 and T%4
    if n>=2: assert T>=7
    if n>=2:
        assert oldT*oldT+3*oldU*oldU+4*oldT*oldU-1==2*oldU*T
print("Exact mod-5, mod-7/9, finite prime checks and 200 Pell trace checks passed.")
