import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
namespace Stage81
open Real
set_option maxHeartbeats 2600000

/-- Rounding three unequal columns. A and C are measured in ten-thousandths.
    The middle column always has relative length 0.334. -/
theorem lengths81 (b d A C : ℕ) (hb : 6≤b) (hd : 10000*b≤d)
    (ha : 3340≤A) (ha' : A≤5300) (hc : C≤3340) (ht : 10010≤A+3340+C) :
    ∃ m n l : ℕ, n≤m ∧ l≤m ∧ d≤(m+n+l)*b ∧
      10000*m*b ≤ A*d ∧ 10000*n*b ≤ 3340*d ∧ 10000*l*b ≤ C*d ∧
      1000*(3*m+4)*b ≤ 1591*d := by
  let f (i : ℕ) := (i*d)/(10000*b)
  have hlo (i : ℕ) : 10000*f i*b ≤ i*d := by
    rw [mul_comm 10000, mul_assoc]
    exact Nat.div_mul_le_self _ _
  have hhi (i : ℕ) : i*d < 10000*(f i+1)*b := by
    rw [mul_comm 10000, mul_assoc, mul_comm (f i+1)]
    exact Nat.lt_mul_div_succ _ (by omega)
  have hmono {i j : ℕ} (h : i≤j) : f i≤f j :=
    Nat.div_le_div_right (Nat.mul_le_mul_right d h)
  refine ⟨f A,f 3340,f C,hmono ha,hmono (hc.trans ha),?_,hlo A,hlo _,hlo C,?_⟩
  · nlinarith only [hhi A,hhi 3340,hhi C,hd,Nat.mul_le_mul_right d ht]
  · nlinarith only [hlo A,hd,Nat.mul_le_mul_right d ha']

theorem gridCost81 (b d m n l A C P X Z W H : ℝ)
    (hd : 0<d) (hp : 34.5≤P) (hw : 0≤W)
    (hm : 0≤m) (hn : 0≤n) (hl : 0≤l)
    (hm' : 10000*m*b ≤ A*d) (hn' : 10000*n*b ≤ 3340*d) (hl' : 10000*l*b ≤ C*d)
    (hx : 3*X ≤ d*P) (hz : Z≤W*b*P)
    (ha : A*W≤10000*H) (hb' : 1/3+0.334*W≤H) (hc : 2/3+C*W/10000≤H) :
    m*Z ≤ H*d*P ∧ X+n*Z ≤ H*d*P ∧ 2*X+l*Z ≤ H*d*P := by
  have hp0 : 0<P := by linarith
  have hdP := mul_pos hd hp0
  have hh (i a : ℝ) (hi : 0 ≤ i) (hi' : 10000*i*b ≤ a*d) :
      10000*(i*Z) ≤ a*W*d*P := by
    linarith only [mul_le_mul_of_nonneg_left hz hi,
      mul_le_mul_of_nonneg_right hi' (mul_nonneg hw hp0.le)]
  refine ⟨?_,?_,?_⟩
  · linarith only [hh m A hm hm', mul_le_mul_of_nonneg_right ha hdP.le]
  · linarith only [hh n 3340 hn hn',hx,mul_le_mul_of_nonneg_right hb' hdP.le]
  · linarith only [hh l C hl hl',hx,mul_le_mul_of_nonneg_right hc hdP.le]

theorem finalCost81 (b d K N P H : ℝ)
    (hb : 6≤b) (hd : 0<d) (hK : 0<K) (hK' : 1000*K*b≤1591*d)
    (hN : N≤K+1) (hN' : d≤(N-1)*b)
    (hlog : log K ≤ 29) (hgap : 18.3 < (1-H)*b*P) :
    K*log 2+(K+1-N)*log K+H*d*P < d*P := by
  apply lt_of_mul_lt_mul_left _ (show 0≤b by linarith)
  have h : K*log 2+(K+1-N)*log K ≤ K*0.694+(K+1-N)*29 := by
    have H2 : log 2 ≤ 0.694 := by linarith [log_two_lt_d9]
    exact add_le_add (mul_le_mul_of_nonneg_left H2 hK.le)
      (mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hN))
  linarith only [hK',hN',mul_lt_mul_of_pos_right hgap hd,
    mul_le_mul_of_nonneg_left h (show 0≤b by linarith),hd]

end Stage81
#print axioms Stage81.lengths81
#print axioms Stage81.gridCost81
#print axioms Stage81.finalCost81
