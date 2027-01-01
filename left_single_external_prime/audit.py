from itertools import product
for c,U,V in product(range(1,5),repeat=3):
    x=c*U*U%5
    y=c*V*V%5
    if x in (1,2) and y in (1,2):
        assert x==y
assert (3**3+1)//4==7
assert (3**9+1)//4==7*19*37
assert 2**12-1==3**2*5*7*13
primes=(3,5,7,13,19,37)
assert all(all(p%i for i in range(2,int(p**0.5)+1)) for p in primes)
charts=[]
for e,f,t in product(range(2,8),range(8),range(1,8)):
    if (e+1)*(f+1)*t <= (6 if f==0 else 7):
        assert (f==0 and t==1 and e<=5) or (f==0 and e==2 and t==2) or (f==1 and e==2 and t==1)
        charts.append((e,f,t))
print("Modulo-5 square-class audit passed; divisor-budget charts:",charts)
