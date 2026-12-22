"""Reproduce the adversarial review's independent DFS and log checks."""
from itertools import product
from random import Random
from ast import literal_eval
from collections import Counter
import multi_linked as m
import linked_exponent_sieve as l

def random_checks():
    rng=Random(850);tested=0
    for _ in range(300):
        dims=(1+rng.randrange(3),1+rng.randrange(2),1+rng.randrange(2))
        def equation(d):
            return (tuple(rng.randrange(-6,7) for _ in range(d)),rng.randrange(-6,7),rng.randrange(1,4))
        rows=tuple(tuple(equation(d) for _ in range(rng.randrange(3))) for d in dims)
        def possible(eq,d):
            return any(all((sum(z*u for z,u in zip(a,vec))-b)%(1<<k)==0 for a,b,k in eq)
                       for vec in product(range(8),repeat=d))
        assert tuple(l.feasible(r) for r in rows)==tuple(possible(r,d) for r,d in zip(rows,dims))
        if not all(l.feasible(r) for r in rows):continue
        tested+=1
        choices=tuple((q,tuple(tuple(equation(d) for d in dims) for _ in range(rng.randrange(1,4)))) for q in range(rng.randrange(1,4)))
        brute=any(all(possible(rows[i]+tuple(t[i] for t in assignment),d) for i,d in enumerate(dims))
                  for assignment in product(*(a[1] for a in choices)))
        got,_=m.search(rows,choices,10000)
        assert (got=='possible')==brute and got!='budget'
        for cutoff in (0,1,2,3):
            got,n=m.search(rows,choices,cutoff)
            assert n<=cutoff and (got=='budget' or (got=='possible')==brute)
    assert tested==137
    print("300 support systems, 137 simultaneous systems and 548 low-budget checks passed.")

def audit(path,lo,hi):
    last=lo-1;totals=Counter();blocks=0
    lines=open(path).read().splitlines()
    for line in lines[:-2]:
        a,b,raw=line.split(" ",2)
        a,b=int(a),int(b);c=Counter(dict(literal_eval(raw)))
        assert a==last+1 and c["starts"]==b-a+1
        assert c["starts"]==sum(c[k] for k in ("single_support","baseline_unique","fixed_unique","multi_unique","pell_unique","unresolved"))
        assert c["fixed_candidates"]==c["single_candidates"]+sum(c["exclude_"+k] for k in ("support_joint","new_prime","linked_prime"))
        assert c["single_candidates"]==c["multi_candidates"]+c["exclude_multi"]
        assert c["multi_candidates"]==c["multi_possible"]+c["multi_budget"]==sum(c["pell_"+k] for k in ("fundamental_outside_prime","rank_mod_excluded","square_pair","budget"))
        assert c["unresolved"]==c["multi_budget"]==c["pell_budget"]==0
        totals.update(c);last=b;blocks+=1
    assert last==hi and totals["starts"]==hi-lo+1
    assert lines[-2]=="TOTALS "+str(sorted(totals.items()))
    assert lines[-1]==f"Verified {lo} {hi} without a partner height cutoff."
    print(path,blocks,totals["starts"],"starts; all accounting checks passed.")

if __name__=="__main__":
    assert __debug__
    random_checks()
    audit("multi_extension.log",12000001,13000000)
    audit("multi_reverify.log",10000001,12000000)
