"""Generate and independently verify the 91 integer Padé certificates.

For each odd u in 3..15, let f_j be the coefficient of x^j in
(1+x)^(-u/2). Start from the hypergeometric coefficients of a [j/k]
Padé denominator B, with B(0)=1, and verify that the coefficients
of B*f in degrees j+1..j+k all vanish. Let A be the degree-j
truncation of B*f and clear denominators of both lists together.

Run python3 make75.py > Data75.lean
"""
from fractions import Fraction
from math import comb, gcd, lcm

def polynomials(j, k, u):
    h = Fraction(u, 2)
    f = [Fraction(1)]
    for i in range(1, j+k+1):
        f.append(-f[-1]*(h+i-1)/i)
    b = [Fraction(1)]
    for i in range(1, k+1):
        b.append(b[-1]*Fraction(k+1-i, i)*(h+j+1-i)/(j+k+1-i))
    a = [sum(b[i]*f[n-i] for i in range(min(k, n)+1))
         for n in range(j+k+1)]
    assert a[j+1:] == [0]*k
    a = a[:j+1]
    M = lcm(*(x.denominator for x in a+b))
    A = [int(x*M) for x in a]
    B = [int(x*M) for x in b]
    assert gcd(*(A+B)) == 1
    return A, B


def check(j, k, u, A, B):
    def mul(f, g):
        fg = [0]*(len(f)+len(g)-1)
        for i, x in enumerate(f):
            for m, y in enumerate(g):
                fg[i+m] += x*y
        return fg
    n = j+k+1
    left = mul(mul(A, A), [comb(u, i) for i in range(u+1)])
    right = mul(B, B)
    assert left[:n] == right+[0]*(n-len(right))
    assert 0 < A[0] == B[0]
    v = (B[0] & -B[0]).bit_length()-1
    assert (B[0] >> v) < 970000000000000
    assert max(sum(map(abs,A)),sum(map(abs,B))) < 970000000000000**2
    assert all((16**i*b) % 2**(v+1)==0 for i,b in enumerate(B) if i)
    assert 2*v <= 4*(n-1)
    return v

def main():
    pairs = {}
    vals = {}
    print("import Two75\nnamespace Stage75")
    for k in range(1,14):
        for u in range(3,16,2):
            A,B=polynomials(2*k,k,u)
            pairs[k,u]=A,B
            v=check(2*k,k,u,A,B)
            assert vals.setdefault(k,v)==v
    print("def val75 : Nat → Nat")
    for k,v in vals.items():
        print(f"  | {k} => {v}")
    print("  | _ => 0")
    for i,name in enumerate(("num75","den75")):
        print(f"def {name} : Nat → Nat → List Int")
        for (k,u), pair in pairs.items():
            print(f"  | {k}, {u} => {pair[i]}")
        print("  | _, _ => []")
    print("end Stage75")

if __name__=="__main__":
    main()
