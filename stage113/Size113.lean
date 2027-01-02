import Main113

/-! Explicit inversion of a logarithmic loss. -/
namespace Stage113
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112
set_option maxHeartbeats 2300000

def weight113 (E : ℕ) :=
  4 * 30^(E.primeFactors.card+4) * (E.primeFactors.card+1)^5 * (1+Nat.log 2 E) *
    ∏ p ∈ E.primeFactors, (1+Nat.log 2 p)

def scale113 (E : ℕ) := 3*weight113 E+Nat.log 2 E+10
def bits113 (E : ℕ) := scale113 E*(2*Nat.log 2 (scale113 E)+8)

private theorem fastPow113 (s t : ℕ) (h : 2*s+6≤t) :
    2^(s+1)*(2+t)<2^t := by
  induction t, h using Nat.le_induction with
  | base =>
    have h1 : s<2^s := Nat.lt_two_pow_self
    have h2 : (2:ℕ)^(2*s+6)=2^(s+1)*(2^s*32) := by
      rw [show 2*s+6=s+1+(s+5) by omega,pow_add,pow_add 2 s 5]
      norm_num
    rw [h2]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  | succ t _ ih =>
    rw [pow_succ 2 t]
    have := Nat.mul_lt_mul_of_pos_right ih (by decide : 0<2)
    apply lt_of_le_of_lt _ this
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

theorem invert113 {m A : ℕ} (hm : 0<m) (h : m≤A*(2+Nat.log 2 m)) :
    m≤A*(2*Nat.log 2 A+8) := by
  have ht : Nat.log 2 m<2*Nat.log 2 A+6 := by
    by_contra! hle
    have h1 := Nat.pow_log_le_self 2 hm.ne'
    have h2 := Nat.mul_le_mul_right (2+Nat.log 2 m)
      (Nat.lt_pow_succ_log_self (by decide : 1<2) A).le
    exact (fastPow113 _ _ hle).not_ge (le_trans h1 (le_trans h h2))
  exact le_trans h (Nat.mul_le_mul_left _ (by omega))

theorem estimate113 {x y u v : ℕ} (hx : 0<x) (hxy : x<y) (hu : 0<u)
    (hv : 0<v) (he : v*(y-x)=u*block95 x) :
    y+2<2^(3*(Nat.log 2 x+2)+Nat.log 2 (2*u+v)+1) := by
  have h1 := Nat.lt_pow_succ_log_self (by decide : 1<2) x
  have h2 := Nat.lt_pow_succ_log_self (by decide : 1<2) (2*u+v)
  have h3 : x+2≤2^(Nat.log 2 x+2) := by rw [pow_succ];omega
  have h4 : y+2≤(2*u+v)*(x+2)^3 := by
    have hdiff := Nat.le_mul_of_pos_left (y-x) hv
    rw [he] at hdiff
    unfold block95 at hdiff
    have hb : x*(x+1)*(x+2)≤(x+2)^3 := by
      rw [pow_succ,sq]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    have hh := Nat.mul_le_mul_left u hb
    have h5 := Nat.le_self_pow (by decide : 3≠0) (x+2)
    have h6 := Nat.le_mul_of_pos_left ((x+2)^3) hu
    linarith only [hdiff,hh,h5,h6,show y-x+x=y by omega, Nat.zero_le (v*(x+2)^3)]
  rw [add_assoc,pow_add,mul_comm 3,pow_mul,mul_comm (_ ^3)]
  exact lt_of_le_of_lt h4 (Nat.mul_lt_mul_of_lt_of_le h2 (Nat.pow_le_pow_left h3 _) (by positivity))

end Stage113
