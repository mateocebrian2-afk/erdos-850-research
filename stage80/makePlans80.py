"""Generate exact rational certificates for the generalized ternary plan."""
from fractions import Fraction as Q
from math import ceil, isqrt

# lo, hi, v, target d, W, H, 100 r/W
plans = [
 (450,1642,31,17000000,28,16,122),
 (864,900,31,219000000000,38,21,124),
 (864,900,1000,1200000000000,41,21,124),
 (900,1000,31,365000000000,39,22,123),
 (900,1000,1000,2300000000000,42,22,123),
 (970,1128,31,2040000000000,41,23,123),
 (1000,1248,31,1533000000000,41,23,123),
 (1000,1248,1000,9660000000000,44,23,123),
 (1128,1170,31,20367000000000,44,24,123),
 (1128,1170,1000,128340000000000,47,24,124),
 (1170,1248,31,20367000000000,45,25,123),
 (1170,1248,1000,128340000000000,47,25,124),
 (1248,1642,31,109427000000000,46,26,123),
 (1248,1642,1000,690000000000000,49,26,123),
]

def up(x, den=100000):
    return Q(ceil(x*den), den)

def sqrt_up(x, den=100000):
    n = isqrt(ceil(x*den**2))
    return Q(n+int(n*n < x*den**2), den)

def cert(lo,hi,v,T,W,H,s):
    L=1+Q(T,lo)
    r=Q(s*W,100)
    k = (v*lo)//r
    R = up(r+r/k)
    D = up(Q(W,H)+Q(W,k))
    A = sqrt_up((H**2-1)*R**2/lo**2)
    Z = sqrt_up(A*A+(Q('.631')*D)**2)
    G = sqrt_up(W*(W**2-1)*H*D)
    F = up(max((H-1)*R*L/Q('2.52'), hi*D*L/4), 1000)
    mf = (ceil(F**128)-1).bit_length()
    mk = ((2*W*k)**128-1).bit_length()
    assert W>=2 and H>0 and k>0 and F>=1 and lo>0 and hi>=lo and L>=1
    assert W <= r <= R <= Q(4*W,3) and r <= (R-r)*k and r*k<=v*lo
    assert Q(W,H)+Q(W,k) <= D
    assert (H-1)*R*L <= 4*Q('.630')*F and hi*D*L<=4*F
    assert Q(H,lo)+Q('.631')*D/r<=1
    assert A>=0 and (H**2-1)*R**2 <= (A*lo)**2
    assert Z>=0 and A**2+(Q('.631')*D)**2 <= Z**2
    assert G>=0 and W*(W**2-1)*H*D <= G**2
    assert F**128<=2**mf and (2*W*k)**128<=2**mk
    log_cost = Q(W,2)*((mf*Q('.694')/128+Q('1.5'))/Q('1.098')
                       +2*(mk*Q('.694')/128)/(k*Q('1.098')))
    upper = G/12*(A+Q('.631')*D+Z)+log_cost
    lower = W*r-Q(9,26)*r**2-Q(3,2)*W-Q(2*W,k)
    assert upper < lower, (lo, hi, lower-upper)
    return k, mf, mk, L, r, R, D, A, Z, G, F

def fmt(x):
    return str(x.numerator) if x.denominator==1 else f'({x.numerator}/{x.denominator})'

if __name__ == '__main__':
    print("""import Plan80

/- Generated with makePlans80.py. Each certificate is verified in Lean. -/
namespace Stage80
set_option maxHeartbeats 0
set_option exponentiation.threshold 8000
""")
    for plan in plans:
        lo,hi,v,T,W,H,s=plan
        k,mf,mk,L,*rest=cert(*plan)
        print(f"""theorem plan{lo}v{v} (t : ℕ) (w : ℝ) (hw : {lo}≤w) (hw' : w≤{hi}) (htw : {v}*w≤t) :
    ∃ L : ℝ, 1 ≤ L ∧ {T} ≤ (L-1)*w ∧ feasible80 t w L := by
  refine ⟨{fmt(L)},by norm_num,by linarith only [hw],?_⟩
  refine rationalPlan80 t {W} {H} {k} {lo} {hi} {mf} {mk} {v} w {fmt(L)}
    {' '.join(map(fmt,rest))}
    {'?_ '*5}hw hw' htw {' '.join(['?_']*19)}
  all_goals norm_num
""")
    print("end Stage80")
