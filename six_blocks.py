"""Exact certificates for SIX_BLOCKS.md. Standard library only."""
from fractions import Fraction as F
from itertools import combinations

if not __debug__:
    raise RuntimeError("Enable assertions")

# Coefficients from a finite linear program, checked without the optimizer.
WEIGHTS = {
    (1, 2, 3, 4, 5, 8): 168770,
    (1, 2, 3, 4, 5, 9): 43125,
    (1, 2, 3, 4, 5, 10): 178754,
    (1, 2, 3, 4, 5, 11): 16097,
    (1, 2, 3, 4, 6, 7): 79613,
    (1, 2, 3, 4, 6, 11): 32452,
    (1, 2, 3, 4, 7, 13): 16176,
    (1, 2, 3, 4, 7, 15): 53751,
    (1, 2, 3, 4, 7, 16): 2634,
    (1, 2, 3, 4, 7, 18): 81004,
    (1, 2, 3, 4, 8, 9): 184629,
    (1, 2, 3, 5, 6, 8): 16814,
    (1, 2, 3, 5, 6, 10): 3855,
    (1, 2, 3, 5, 6, 14): 28052,
    (1, 2, 3, 5, 6, 16): 111005,
    (1, 2, 3, 5, 6, 17): 50896,
    (1, 2, 3, 5, 6, 18): 69205,
    (1, 2, 3, 5, 7, 8): 219954,
    (1, 2, 3, 6, 7, 8): 64724,
    (1, 2, 3, 6, 7, 9): 41837,
    (1, 2, 4, 5, 6, 9): 114033,
    (1, 2, 4, 5, 6, 17): 19961,
    (1, 2, 4, 5, 7, 13): 18598,
    (1, 2, 4, 6, 7, 13): 6100,
    (1, 2, 4, 6, 7, 15): 245536,
    (1, 3, 4, 5, 6, 9): 69153,
    (1, 3, 4, 5, 6, 10): 68054,
    (1, 3, 4, 5, 6, 13): 15353,
    (1, 3, 4, 5, 6, 14): 22476,
    (1, 3, 4, 5, 7, 13): 27078,
}
DUAL = {
    2: 39035,
    3: 39035,
    4: 38630,
    5: 36938,
    6: 36938,
    7: 34436,
    8: 30852,
    9: 20993,
    10: 15460,
    11: 5877,
    12: 616,
    13: 1808,
    14: 405,
    17: 1918,
    23: 836,
    25: 2097,
    26: 1052,
    28: 618,
    29: 1498,
    31: 128,
    33: 2097,
    38: 242,
    41: 880,
    46: 1045,
    47: 1538,
    49: 2294,
    57: 512,
    58: 640,
    65: 1176,
    89: 163,
}

D, LOSS, KEEP = 2069689, 202114, 1867575
assert LOSS + KEEP == D
assert sum(WEIGHTS.values()) == D and min(WEIGHTS.values()) > 0
assert sum((v-1)*w for v,w in DUAL.items()) == D and min(DUAL.values()) > 0

def costs(row, bound):
    c = [0]
    for v in range(1, bound + 1):
        c.append(1 + min(c[v-j] for j in row if j <= v))
    return c

# At most 20 for the largest part since 1+2+3+4+5 = 15.
rows = [(1,) + a for a in combinations(range(2, 21), 5) if sum(a) <= 34]
assert len(rows) == 324 and set(WEIGHTS).issubset(rows)
cut = 630
lhs = [0]*cut
slope = intercept = F(0)
for row, w in WEIGHTS.items():
    c = costs(row, cut-1)
    for v in range(1, cut):
        lhs[v] += w*(c[v]-1)
    r = row[-1]
    slope += F(w, r)
    intercept += w*max(c[i]-F(i,r) for i in range(r))
assert all(lhs[v] <= LOSS*(v-1) for v in range(1, cut))
assert slope < LOSS and slope*cut + intercept < LOSS*cut + KEEP
print("Primal:", len(WEIGHTS), "rows, verified 1..629 and tail from", cut)
print("Tail slope and intercept:", slope, intercept)
print("Tight exponents:", [v for v in range(1,cut) if lhs[v] == LOSS*(v-1)])

# Different calculation for the dual. Bit i marks reachable sum i.
def by_layers(row, bound):
    mask = (1 << (bound+1))-1
    reached = frontier = 1
    c = [0]*(bound+1)
    d = 0
    while reached != mask:
        d += 1
        nxt = 0
        for j in row:
            nxt |= frontier << j
        frontier = nxt & mask & ~reached
        assert frontier
        reached |= frontier
        bits = frontier
        while bits:
            i = (bits & -bits).bit_length()-1
            c[i] = d
            bits &= bits-1
    return c

scores = {}
for row in rows:
    c = by_layers(row, max(DUAL))
    assert c == costs(row, max(DUAL))
    scores[row] = sum(w*(c[v]-1) for v,w in DUAL.items())
assert min(scores.values()) == LOSS
assert all(scores[row] == LOSS for row in WEIGHTS)
print("Dual:", len(rows), "rows, minimum", min(scores.values()),
      "attained by", list(scores.values()).count(LOSS))
print("Optimal retained fraction:", F(KEEP,D))

# Selected numerical checks only. This does not verify the length comparison.
e, K, R = F(1,2**22), 2**600, 2**960
d, b, h, B = 500, 866, 55, 48520
mu = F(b,2) + F(3*d*(d+1),2*(b+1))
assert b*(b+1) <= 3*d*(d+1) <= (b+1)*(b+2)
assert h*(mu+F(b,K))+b < B
C = 3*(h+1)*(b+d)
alpha = F(1,412000)
assert 2*C-B+2*(d-1) == 411454
assert 411454*alpha + 3*e < 1 and e*K > d-1
M = (111*(2**22+3)+24)//25
G = (40*M+1)**2
W = 112*(2*(G+1)**10+13)
Ns = F(1,1408)
box = e*Ns/44
scale = (K+1)*110*8*2**818*(8/box**2)**22
assert M == 18622724 and W < K and F(57,100)*R**8 >= scale
assert (13/Ns + 6)*W*256*scale <= R**4
assert 1141*(3+960*86//3) == 31403743
print("Selected checks: degree, grid, scale inequalities (13), cutoff arithmetic OK")

gs = (d-1)*alpha-43*e
gamma = B*F(100001,100000*7*h)*alpha+3*e
def surplus(lower):
    return lower*gs/7 - gamma - 2*e
assert surplus(F(179963,100000)) > 6*e
assert 0 < gs < 1
for retained, rho in [(F(9,10), F(1011,1000)), (F(KEEP,D), F(10163,10000))]:
    lower = retained*(3-rho-F(1,10**6))
    margin = surplus(lower)
    assert margin > e/100 > F(4,K)
    print("Conditional exponent", rho, "surplus / e =", margin/e)
