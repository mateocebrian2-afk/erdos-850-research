"""Independent finite check of the coefficient sieve in Balance90.lean."""
from math import isqrt, prod
from functools import lru_cache

@lru_cache(None)
def has_local_row(m, a, b, c):
    sixth = {pow(t, 6, m) for t in range(m)}
    for x in range(m):
        for y in range(m):
            values = [q*(x+i)*(y+i) % m for i,q in enumerate((a,b,c))]
            if all(t in sixth for t in values) and prod(values)%m == pow(2*(y-x),6,m):
                return True
    return False

def verify():
    mods = [7,9,13,16,19,31,37,43,27,64,25,61,73,97,81,49]
    counts = [0]*(len(mods)+2)
    for a in range(1,8001):
        for b in range(1,8000//a+1):
            for c in range(1,8000//(a*b)+1):
                counts[0] += 1
                if sum(isqrt(q)**2 == q for q in (a,b,c)) >= 2:
                    continue
                counts[1] += 1
                for j,m in enumerate(mods,2):
                    if not has_local_row(m,a%m,b%m,c%m):
                        break
                    counts[j] += 1
                else:
                    raise ValueError((a,b,c))
    for label,count in zip(['full','after squares']+mods,counts):
        print(label,count)
    if counts != [379742,319588,91875,24022,7134,2967,991,546,208,110,100,50,32,20,14,10,4,0]:
        raise ValueError(counts)

if __name__ == "__main__":
    verify()
