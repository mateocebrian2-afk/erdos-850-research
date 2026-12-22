"""Finite pattern audit of the survivors of multi_linked_control.log.
Not a proof about other starts or uniqueness of the small square-class triples.
"""
from ast import literal_eval
from collections import Counter
from math import prod
import verify_smaller as v

with open("multi_linked_control.log") as f:
    rows=[literal_eval(line[9:]) for line in f if line.startswith("Survivor ")]
counts=Counter(row[2] for row in rows)
spf=v.sieve(136)
representative={}
for y in range(1,135):
    F=tuple(prod(v.sf(y+i,spf)) for i in range(3))
    if F in counts:representative.setdefault(F,y)
print("Surviving instances",len(rows),"distinct squarefree triples",len(counts))
for F,n in counts.most_common():
    print(F,n,"least observed representative",representative.get(F))
print("Represented instances",sum(counts[F] for F in representative))
assert len(rows)==43 and len(counts)==len(representative)==13
