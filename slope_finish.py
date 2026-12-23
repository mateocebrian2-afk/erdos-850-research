"""Cross-check the logs and finish the 32 residual rows by exponent classes modulo 3."""
from ast import literal_eval
from itertools import product
from math import gcd, prod
from pathlib import Path


def finish(a, b, d, s):
    states = set(product(*[tuple(prod(p**e for p, e in zip(block, exps))
                                  for exps in product(range(3), repeat=len(block)))
                           for block in s]))
    for q in range(3, 242):
        if any(q % z == 0 for z in range(2, q)) or (a*b) % q == 0:
            continue
        # Construct the possible numerators scaled by b, without any inverses.
        tables = []
        for i in range(3):
            tab = {}
            for v in set(z[i] for z in states):
                residues = {0} if q in s[i] else {b*v % q}
                for p in s[i]:
                    residues = {r*pow(p, 3*k, q) % q
                                for r in residues for k in range(q-1)}
                for w in residues:
                    tab.setdefault(w, set()).add(v)
            tables.append(tab)
        keep = set()
        for x in range(q):
            opts = []
            for i in range(3):
                if q in s[i] and (x+i) % q:
                    break
                val = d[i]*(b+a*(x+(i+1)%3)*(x+(i+2)%3)) % q
                opts.append(tables[i].get(val, set()))
            else:
                keep.update(product(*opts))
        states &= keep
        if not states:
            return q
    raise AssertionError((a,b,d,s,states))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    rows = [literal_eval(line[10:]) for line in Path('slope1000.log').read_text().splitlines()
            if line.startswith('Remaining ')]
    audit = [tuple(map(int, line.split()[1:])) for line in Path('audit_slope.log').read_text().splitlines()
             if line.startswith('survivors ')]
    assert len(rows) == len(audit) == 32
    assert sorted(audit) == sorted((a,b,*d,*map(prod,s)) for a,b,d,s in rows)
    print('Both implementations agree on all 32 rows.')
    assert sum(gcd(a,b)==1 for a in range(1,500) for b in range(1,1001-2*a)) == 152095
    for a,b,d,s in rows:
        q = finish(a,b,d,s)
        print(a,b,d,s,'empty by',q)
    print('No remaining assignments.')
