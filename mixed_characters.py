"""Simultaneous odd-order residue characters for exact three-position supports.

S and F are validated supports and squarefree parts from the project driver.
A search budget or a nonempty relaxation cannot certify an exclusion.
"""
from functools import lru_cache
from itertools import product
from math import prod

EXTERNAL = (7, 11, 13, 19, 31, 37, 41, 43, 61, 67, 71, 73, 79, 97, 103, 109)


def character(a, p, ell):
    """p prime and ell dividing p-1."""
    return pow(a, (p-1)//ell, p)


def exponent_options(S, i, ell):
    # A tuple encodes the exponents themselves modulo ell, independently
    # of their prescribed parity. Internal primes determine exact targets.
    rows = [(p, character(i-j,p,ell))
            for j,s in enumerate(S) if i != j
            for p in s if (p-1) % ell == 0]
    for e in product(range(ell), repeat=len(S[i])):
        n = prod(p**a for p,a in zip(S[i],e))
        if all(character(n,p,ell) == target for p,target in rows):
            yield n


@lru_cache(maxsize=512)
def targets(q, ell, signs):
    # Nonzero consecutive residues with the required three squareclasses.
    return tuple(sorted({tuple(character(t+i,q,ell) for i in range(3))
                         for t in range(1,q-2)
                         if all(character(t+i,q,2) == signs[i] for i in range(3))}))


def constraints(S, F, ell, external=EXTERNAL):
    """One bit per surviving exponent tuple in each coordinate."""
    options = [tuple(exponent_options(S,i,ell)) for i in range(3)]
    root = tuple((1 << len(c))-1 for c in options)
    rows = []
    internal = set().union(*S)
    for q in external:
        if q in internal or (q-1) % ell:
            continue
        masks = []
        for coordinate in options:
            by_value = {}
            for k,n in enumerate(coordinate):
                a = character(n,q,ell)
                by_value[a] = by_value.get(a,0) | (1 << k)
            masks.append(by_value)
        signs = tuple(character(f,q,2) for f in F)
        choices = []
        for t in targets(q,ell,signs):
            bits = tuple(row.get(v,0) for row,v in zip(masks,t))
            if all(bits):
                choices.append(bits)
        if not choices:
            return root, ((q,()),)
        rows.append((q,tuple(choices)))
    return root, tuple(sorted(rows,key=lambda r:(len(r[1]),r[0])))


def screen(S, F, ell=3, external=EXTERNAL, budget=3000):
    """Return rejection type, possible or budget, and primes examined.

    The external argument must contain primes. ell is 3 or 5. All S_i are
    distinct-prime tuples, with only 2 allowed to occur at both endpoints.
    """
    if ell not in (3,5) or budget < 0:
        raise ValueError("use ell=3 or 5 and a nonnegative budget")
    root, rows = constraints(S,F,ell,external)
    if not all(root):
        return "internal", ()
    if rows and not rows[0][1]:
        return "single", (rows[0][0],)
    visited = 0

    def search(pos, current):
        nonlocal visited
        if pos == len(rows):
            return "possible"
        for bits in rows[pos][1]:
            if visited >= budget:
                return "budget"
            visited += 1
            keep = tuple(a & b for a,b in zip(current,bits))
            if all(keep):
                result = search(pos+1,keep)
                if result != "joint":
                    return result
        return "joint"

    return search(0,root), tuple(q for q,_ in rows)


def rejected(status):
    return status in ("internal", "single", "joint")
