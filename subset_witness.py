"""Find small witnesses to the limitation of external 2-power tests."""
from math import prod
from pathlib import Path
from check_mixed import factors


def sf(n):
    for p in factors(n):
        while n%(p*p)==0:n//=p*p
    return n


def witness(x,F,t):
    for i in range(3):
        if sf(t+i)!=F[i] or (x+i)%prod(factors(t+i)):return False
        for j in range(3):
            if i==j:continue
            for q in factors(x+j):
                if q==2:continue
                h=q-1
                while h%2==0:h//=2
                if pow(t+i,h,q)!=pow(i-j,h,q):return False
    return True


if __name__=='__main__':
    found=0
    for line in Path('mixed_sieve.log').read_text().splitlines():
        if line.startswith('summary'):continue
        x,a,b,c,E,*Q=map(int,line.split())
        F=(a,b,c)
        t=next((t for t in range(1,135) if witness(x,F,t)),None)
        if t:
            assert t<x and any((t+i)%prod(factors(x+i)) for i in range(3))
            assert E not in (4,8)
            print(x,a,b,c,t)
            found+=1
    print('witnesses',found)
    assert found==43
