"""Small direct check. Does not use the m,K,n equations or high-degree bounds."""


def powers_and_divisors(n):
    factors = []
    t = 2
    while t*t <= n:
        if n%t == 0:
            power = 1
            while n%t == 0:
                n //= t
                power *= t
            factors.append((t, power))
        t += 1 if t == 2 else 2
    if n > 1:
        factors.append((n,n))
    divisors = [1]
    for base, power in factors:
        previous = divisors[:]
        while power > 1:
            divisors.extend(x*power for x in previous)
            power //= base
    return factors, divisors


def same(x,y):
    return not pow(x, y.bit_length(), y) and not pow(y, x.bit_length(), x)


def scan(limit):
    params = two = three = 0
    hits = set()
    for q in range(2,limit+1):
        factors, _ = powers_and_divisors(q)
        if len(factors) != 1:
            continue
        p = factors[0][0]
        R = p
        while R**4 < q**15:
            params += 1
            _, divisors = powers_and_divisors(2*(R-1))
            for xi in divisors:
                for s in (-2,-1,1,2):
                    xj = xi+s
                    if xj<1 or xj%q or (xj//q)%p == 0:
                        continue
                    yj = R*xj
                    yi = yj-s
                    if yi%xi or not same(xi,yi):
                        continue
                    for i in range(3):
                        j = i+s
                        if not 0<=j<=2 or xi<=i:
                            continue
                        two += 1
                        hits.add((xi-i,yi-i))
                        k = 3-i-j
                        if same(xi-i+k,yi-i+k):
                            three += 1
            R *= p
    print("Q limit, ratios with Q, two placements, distinct starts, triples:",
          limit,params,two,len(hits),three)
    assert (252,32256) in hits and not three


if __name__ == "__main__":
    scan(4096)
