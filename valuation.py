from search import factor,primes
from partition import patterns,possible
import sys,json
def viable_witness(g,M,B):
    D=M-g
    for p,b in factor(D).items():
        if p not in B or b%2 or (p==2 and g==2):continue
        if p==2:
            if (D//p**b)*pow(M,-1,8)%8==1:return True
        else:
            t=(D//p**b)*pow(M,-1,p)%p
            if pow(t,(p-1)//2,p)==1:return True
    return False
def test(g,M,qs):
    survivors=[];cert=[]
    for A,B,C in patterns(g,M):
        if not viable_witness(g,M,B):
            cert.append([A,B,C,"valuation"]);continue
        for q in sorted(set(A+B+C+tuple(qs)),key=lambda q:(q not in A+B+C,q)):
            if not possible(g,M,A,B,C,q):
                cert.append([A,B,C,q]);break
        else:survivors.append([A,B,C])
    return survivors,cert
if __name__=='__main__':
    lo,hi,Q=map(int,sys.argv[1:])
    qs=primes(Q)
    for M in range(lo,hi+1):
        for g in (1,2):
            s,c=test(g,M,qs)
            print(json.dumps(dict(M=M,g=g,survivors=s,certificates=c)),flush=True)
