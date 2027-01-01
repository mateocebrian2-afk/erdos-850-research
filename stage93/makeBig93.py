"""Generate Big93.lean and Size93.lean using exact integer arithmetic."""
from math import comb, gcd
from pathlib import Path
import sympy as sp

dest = Path(__file__).resolve().parent
parity = 0
mons = [(i,j) for j in range(27) for i in range(53-2*j)
        if (i+j)%2 == parity and 17*i+90*j >= 810]
conditions = [(a,b) for b in range(9) for a in range((810-90*b+16)//17)]
matrix = sp.Matrix([[comb(i,a)*comb(j,b) for i,j in mons] for a,b in conditions])
kernel = sp.polys.matrices.DomainMatrix.from_Matrix(matrix,fmt='dense').nullspace().to_Matrix()
assert kernel.shape == (1,244)
row = list(map(int,kernel.row(0)))
normalizer = gcd(*row)*(1 if row[-1]>0 else -1)
P = {m:n//normalizer for m,n in zip(mons,row) if n}
assert P[(0,26)] == 10076031212019802954444411979957552460937500

def balanced(entries):
    if len(entries)==1:
        return entries[0]
    half=len(entries)//2
    return '('+balanced(entries[:half])+' +\n  '+balanced(entries[half:])+')'
def term(m,c):
    i,j = m
    return f'(({c}:ℤ)*X^({i}:ℕ)*Y^({j}:ℕ))'

hdr = """namespace Stage93

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
"""
big = 'import GrowthForm90\n\n'+hdr+'''
/-- Even auxiliary polynomial of weighted degree 52.
    Each monomial at each local center has 17i + 90j ≥ 810. -/
def big93 (X Y : ℤ) : ℤ :=
  '''+balanced([term(m,c) for m,c in P.items()])+'\n\nend Stage93\n'
(dest/'Big93.lean').write_text(big)

def proof(m,c):
    i,j = m
    if i+2*j<52:
        thm = 'lowP' if c>0 else 'lowN'
    elif (i,j)==(0,26):
        return f'(lead (X:=X) (Y:=Y) {c})'
    elif (i,j)==(4,24):
        return f'(top hx hy {c} (by decide))'
    else:
        thm = 'high' if c>0 else 'negHigh'
        if c<0:
            i-=4
            assert i>=0
    return f'({thm} hx hy {i} {j} ({c}) (by decide) (by decide))'

def join(entries,depth=0):
    if len(entries)==1:
        return entries[0]
    half=len(entries)//2
    child='\n'+' '*(4+2*depth)
    return '(join'+child+join(entries[:half],depth+1)+child+join(entries[half:],depth+1)+')'

size = """import Big93

namespace Stage93

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
private def bound (X Y z l m u : ℤ) : Prop :=
  l*Y^26 + m*(X^4*Y^24) ≤ 2^27*z ∧ 2^27*z ≤ u*Y^26

private theorem join {X Y z l m u w p q r : ℤ}
    (h : bound X Y z l m u) (k : bound X Y w p q r) :
    bound X Y (z+w) (l+p) (m+q) (u+r) := by
  unfold bound at *
  rw [mul_add, add_mul, add_mul, add_mul]
  constructor
  · linarith only [h.1,k.1]
  · exact add_le_add h.2 k.2

private theorem weight {X Y : ℤ} (hx : 0 < X) (hy : X^2 ≤ Y)
    {i j k : ℕ} (h : i+2*j ≤ 2*k) : X^i*Y^j ≤ Y^k := by
  have hY : 1 ≤ Y := by nlinarith
  have h2 : (X^i*Y^j)^2 ≤ (Y^k)^2 := by
    rw [mul_pow,←pow_mul,←pow_mul,←pow_mul, mul_comm i 2, mul_comm j 2, mul_comm k 2, pow_mul]
    calc
      _ ≤ Y^i*Y^(2*j) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hy _) (by positivity)
      _ ≤ _ := by rw [←pow_add]; exact pow_le_pow_right₀ hY h
  nlinarith [show 0 ≤ Y^k by positivity]

private theorem lowerWeight {X Y : ℤ} (hx : 2^27 ≤ X) (hy : X^2 ≤ Y)
    {i j : ℕ} (h : i+2*j < 52) : 2^27 * (X^i*Y^j) ≤ Y^26 := by
  have hX : 0 < X := by omega
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hy
  calc
    _ ≤ X*(X^i*Y^j) := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = X^(i+1)*Y^j := by rw [pow_succ'];ring
    _ ≤ _ := weight hX hy (by omega)

private theorem lowP {X Y : ℤ} (hx : 2^27 ≤ X) (hy : X^2 ≤ Y)
    (i j : ℕ) (c : ℤ) (hc : 0 ≤ c) (h : i+2*j < 52) :
    bound X Y (c*X^i*Y^j) 0 0 c := by
  have hX : 0 < X := by omega
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hy
  unfold bound
  rw [zero_mul,zero_mul,add_zero,show (2:ℤ)^27*(c*X^i*Y^j)=c*(2^27*(X^i*Y^j)) by ring]
  exact ⟨by positivity, mul_le_mul_of_nonneg_left (lowerWeight hx hy h) hc⟩

private theorem lowN {X Y : ℤ} (hx : 2^27 ≤ X) (hy : X^2 ≤ Y)
    (i j : ℕ) (c : ℤ) (hc : c ≤ 0) (h : i+2*j < 52) :
    bound X Y (c*X^i*Y^j) c 0 0 := by
  have hX : 0 < X := by omega
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hy
  unfold bound
  rw [zero_mul,zero_mul,add_zero,show (2:ℤ)^27*(c*X^i*Y^j)=c*(2^27*(X^i*Y^j)) by ring]
  exact ⟨mul_le_mul_of_nonpos_left (lowerWeight hx hy h) hc,
    mul_nonpos_of_nonpos_of_nonneg hc (by positivity)⟩

private theorem high {X Y : ℤ} (hx : 2^27 ≤ X) (hy : X^2 ≤ Y)
    (i j : ℕ) (c : ℤ) (hc : 0 ≤ c) (h : i+2*j ≤ 52) :
    bound X Y (c*X^i*Y^j) 0 0 (2^27*c) := by
  have hX : 0 < X := by omega
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hy
  unfold bound
  rw [zero_mul,zero_mul,add_zero, show (2:ℤ)^27*(c*X^i*Y^j)=2^27*c*(X^i*Y^j) by ring]
  exact ⟨by positivity, mul_le_mul_of_nonneg_left (weight hX hy h) (by positivity)⟩

private theorem negHigh {X Y : ℤ} (hx : 2^27 ≤ X) (hy : X^2 ≤ Y)
    (i j : ℕ) (c : ℤ) (hc : c ≤ 0) (h : i+2*j ≤ 48) :
    bound X Y (c*X^(i+4)*Y^j) 0 (2^27*c) 0 := by
  have hX : 0 < X := by omega
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hy
  unfold bound
  rw [zero_mul,zero_add,pow_add,show (2:ℤ)^27*(c*(X^i*X^4)*Y^j)=2^27*c*(X^4*(X^i*Y^j)) by ring]
  have hn : (2:ℤ)^27*c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
  exact ⟨mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left (weight hX hy h) (by positivity)) hn,
    mul_nonpos_of_nonpos_of_nonneg hn (by positivity)⟩

private theorem top {X Y : ℤ} (hx : 2^27 ≤ X) (hy : X^2 ≤ Y)
    (c : ℤ) (hc : 0 ≤ c) :
    bound X Y (c*X^4*Y^24) 0 (2^27*c) (2^27*c) := by
  exact ⟨by ring_nf;exact le_rfl,(high hx hy 4 24 c hc (by decide)).2⟩

private theorem lead {X Y : ℤ} (c : ℤ) :
    bound X Y (c*X^0*Y^26) (2^27*c) 0 (2^27*c) := by
  unfold bound
  simp only [pow_zero,mul_one,zero_mul,add_zero,←mul_assoc]
  exact ⟨le_rfl,le_rfl⟩

private theorem finish {X Y z l m u : ℤ} (hx : 2^27 ≤ X) (hy : X^2 ≤ Y)
    (h : bound X Y z l m u) (hl : 0 < l) (hm : 0 < m) (hu : u < 2^27*2^150) :
    0 < z ∧ z < 2^150 * Y^26 := by
  have hX : 0 < X := by omega
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hy
  have hp := lt_of_lt_of_le (show 0 < l*Y^26 + m*(X^4*Y^24) by positivity) h.1
  have hq := h.2.trans_lt (mul_lt_mul_of_pos_right hu (by positivity))
  rw [mul_assoc] at hq
  exact ⟨pos_of_mul_pos_right hp (by positivity),lt_of_mul_lt_mul_left hq (by positivity)⟩

/-- The terms of weight below 52 gain a factor of 2^27.
    The coefficient of X⁴Y²⁴ dominates all negative terms of weight 52. -/
theorem size93 {X Y : ℤ} (hx : 2^27 ≤ X) (hy : X^2 ≤ Y) :
    0 < big93 X Y ∧ big93 X Y < 2^150*Y^26 := by
  have h := """ + join([proof(m,c) for m,c in P.items()]) + """
  exact finish hx hy h (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Stage93
#print axioms Stage93.size93
"""
(dest/'Size93.lean').write_text(size)

