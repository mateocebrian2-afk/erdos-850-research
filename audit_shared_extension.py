"""Check logged interval coverage and accounting. Does not rerun the sieves."""
from ast import literal_eval
from collections import Counter
from pathlib import Path
from math import gcd, isqrt, prod


def prime_powers(limit):
    # Independent first-stage check by marking primes and their powers.
    flags = bytearray([1]) * (limit+1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p] = bytes((limit-p*p)//p+1)
    small = [p for p in range(2, isqrt(limit)+1) if flags[p]]
    for p in small:
        v = p*p
        while v <= limit:
            flags[v] = 1
            v *= p
    return flags


def audit(filename, lo, hi, powers):
    records = Path(filename).read_text().splitlines()
    assert records[-1] == (f"Verified {lo} {hi} with middle reconstruction and "
                           "squarefree cutoff 5000000 without a partner height cutoff.")
    expected = lo
    total = Counter()
    for line in records[:-2]:
        start, end, entries = line.split(" ", 2)
        c = dict(literal_eval(entries))
        assert all(type(v) is int and v >= 0 for v in c.values())
        assert int(start) == expected
        expected = int(end)+1
        assert expected - int(start) == c["starts"] == 50000
        assert c["single_support"] == sum(
            bool(powers[t] or powers[t+1] or powers[t+2])
            for t in range(int(start),expected))
        assert "unresolved" not in c and c["multi_candidates"] == 0
        assert not any(key.startswith("pell_") for key in c)
        assert c["starts"] == sum(c.get(key,0) for key in (
            "single_support","baseline_unique","partner_quartic_unique",
            "fixed_unique","middle_unique","multi_unique"))
        assert c["baseline_candidates"] >= c["partner_quartic_excluded"] + c["fixed_candidates"]
        assert c["fixed_candidates"] == sum(n for k,n in c.items() if
            k.startswith("middle_") and k not in ("middle_surviving","middle_unique"))
        assert c["middle_surviving"] == c.get("middle_budget",0) + c.get("middle_possible",0)
        assert c["middle_surviving"] == sum(c.get(k,0) for k in (
            "exclude_support_joint","exclude_new_prime","exclude_linked_prime","single_candidates"))
        assert c["single_candidates"] == c.get("exclude_multi",0)
        total.update(c)
    assert expected == hi+1 and total["starts"] == hi-lo+1
    assert records[-2] == "TOTALS " + str(sorted(total.items()))
    print(filename, len(records)-2, "blocks:", lo, hi)
    return total



def anchors():
    import middle_rank as rank
    import middle_reconstruct as mid
    import verify_smaller as v
    for x, F, expected_k in (
        (19154512, (10834,19154513,2), 684090),
        (19419123, (3,4854781,5), 1213695),
    ):
        S = tuple(tuple(v.distinct_factors(x+i)) for i in range(3))
        d = F[0]*F[2] // gcd(F[0],F[2])**2
        status, data = rank.screen(S,F,1500)
        assert status == "possible"
        unit,k,ranks,vals,b,k_end = data
        assert k == expected_k == k_end
        assert prod(p**e for p,e in zip(S[1],vals)) == x+1
        assert mid.check(x,S,F) == ("reconstructed_anchor",x)
        z, r = divmod(x*(x+2),d)
        assert r == 0 and isqrt(z)**2 < z < (isqrt(z)+1)**2
        print("Anchor", x, "d", d, "index", k, "nonsquare quotient", z)


if __name__ == "__main__":
    assert __debug__
    powers = prime_powers(20000002)
    total = audit("shared_extension.log",16000001,17000000,powers)
    total.update(audit("shared_extension_20m.log",17000001,20000000,powers))
    print("Combined", sorted(total.items()))
    anchors()
