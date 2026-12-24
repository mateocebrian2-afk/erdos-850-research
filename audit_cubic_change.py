"""Independent finite check by scanning multiples, then trial division."""
def primes_of(n):
    primes = set()
    a = 2
    while a*a <= n:
        if n % a == 0:
            primes.add(a)
            while n % a == 0:
                n //= a
        a += 1
    if n > 1:
        primes.add(n)
    return primes

def check():
    params = pairs = double = triple = 0
    for base in range(2, 145):
        ratios = [base*c for c in range(1, base*base+1) if base*base % c == 0]
        for ratio in ratios:
            params += 1
            for offset in (-2, -1, 1, 2):  # i-j
                limit = abs(offset)*(ratio-1) - offset
                for u in range(base, limit+1, base):
                    v = u*ratio
                    if u+offset <= 0 or (v+offset) % (u+offset):
                        continue
                    positions = range(max(0, -offset), min(3, 3-offset, u))
                    pairs += len(positions)
                    if primes_of(v+offset) != primes_of(u+offset):
                        continue
                    double += len(positions)
                    for j in positions:
                        if all(primes_of(u-j+l) == primes_of(v-j+l) for l in range(3)):
                            triple += 1
                            print("match", u-j, v-j)
    print("parameters, integral, two supports, three supports:", params, pairs, double, triple)
    if triple:
        raise ArithmeticError("unexpected match")

if __name__ == "__main__":
    check()
