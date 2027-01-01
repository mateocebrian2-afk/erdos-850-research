import Growth77
import Degree79

namespace Stage80
open Real Cubic850 Stage77 Stage79
set_option maxHeartbeats 2400000

/-- At b ≥ 330 the growth threshold already exceeds 1000b. -/
theorem deep80 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hb : 330≤b) :
    1000*b≤d := by
  have hs : 1000*b ≤ scale77 b := by
    have hsq : 1000*b ≤ 4*b^2 := by nlinarith
    rw [scale77]
    split_ifs
    · have h23 : b^2 ≤ b^3 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    all_goals omega
  obtain ⟨w,hw,hl⟩ := growth77 h hpmin hca (by omega)
  obtain ⟨_,_,_,_,_,hx,_⟩ := inputs79 h hca (degree79 h hpmin hca)
  obtain ⟨hp,hq,_,_,_,_,_,_,_,_,_,_,_,he,_⟩ := h
  have hpl := log_pos (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
  have hq' := log_le_log (show (0:ℝ)<q by exact_mod_cast hq.pos)
    (show (q:ℝ)≤((2^a*p^b+1:ℕ):ℝ) by
      exact_mod_cast (show q ≤ 2^a*p^b+1 by rw [he]; exact Nat.le_mul_of_pos_left _ (by positivity)))
  have hlo := mul_le_mul_of_nonneg_right (scaleLe77 (by omega) hw) hpl.le
  have hhi := mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg (α:=ℝ) u)
  have hlt : (scale77 b : ℝ)<d := by
    apply lt_of_mul_lt_mul_right _ hpl.le
    exact (hlo.trans_lt hl).trans_le (hhi.trans hx)
  exact hs.trans (by exact_mod_cast hlt.le)

/-- A pair of rows with the middle exponents rounded up to cover depth d. -/
theorem cost80 (b d u : ℕ) (X Z P : ℝ)
    (hb : 330≤b) (hu : 3≤u) (hu' : u≤21) (ho : Odd u) (hd : 1000*b≤d)
    (hP : 34.5≤P) (hX : (u:ℝ)*X ≤ d*P) (hZ : 0≤Z)
    (hZ1 : 2*Z≤1000*P) (hZ3 : u=3 → 2*Z≤864*P) (hZ5 : u=5 → 2*Z≤900*P)
    (hlog : Real.log d ≤ 0.83*P) :
    let m:=((d+b-1)/b)/2
    let K:=u*m+2
    d≤(2*m+1)*b ∧ K<d ∧
    (K:ℝ)*Real.log 2 + K*Real.log K + X + (m:ℝ)*Z < d*P := by
  intro m K
  let C := (d+b-1)/b
  have hleft : d ≤ (2*m+1)*b := by
    have hC : d≤C*b := by
      have hh : d+b-1 < b*(C+1) := Nat.lt_mul_div_succ _ (by omega)
      rw [mul_add,mul_one,mul_comm b C] at hh
      omega
    have hh : C < 2*(m+1) := Nat.lt_mul_div_succ _ (by decide)
    exact hC.trans (Nat.mul_le_mul_right _ (by omega))
  have hm : 660*m ≤ d+b := by
    have hh := Nat.mul_div_le C 2
    change 2*m ≤ C at hh
    have hmr := (Nat.mul_le_mul_left b hh).trans (Nat.mul_div_le _ _)
    have hmb := Nat.mul_le_mul_right (2*m) hb
    rw [←mul_assoc] at hmb
    omega
  have hK21 : K≤21*m+2 := Nat.add_le_add_right (Nat.mul_le_mul_right m hu') _
  have hK : K<d := by omega
  refine ⟨hleft,hK,?_⟩
  have hP0 : 0<P := by linarith only [hP]
  have hd0 : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have hm' : 660000*(m:ℝ) ≤ 1001*d := by
    exact_mod_cast (show 660000*m ≤ 1001*d by omega)
  have hmP := mul_le_mul_of_nonneg_right hm' hP0.le
  have hmZ {V : ℝ} (hz : 2*Z ≤ V) := mul_le_mul hm' hz (by positivity) (by positivity)
  have hdP := mul_le_mul_of_nonneg_right
    (show (330000:ℝ)≤d by exact_mod_cast (show 330000≤d by omega)) hP0.le
  have hKL : log 2 + log K ≤ 0.86*P := by
    have hk0 : 0 < (K:ℝ) := by unfold K; positivity
    linarith only [log_le_log hk0 (show (K:ℝ)≤d by exact_mod_cast hK.le),
      Real.log_two_lt_d9,hP,hlog]
  have hcost := mul_le_mul_of_nonneg_left hKL (Nat.cast_nonneg (α:=ℝ) K)
  have hke : (K:ℝ) = (u:ℝ)*m+2 := by unfold K; push_cast; rfl
  rcases eq_or_ne u 3 with h3|h3
  · have hZ' := hmZ (hZ3 h3)
    rw [h3] at hX hke
    push_cast at hX hke
    linarith only [hcost,congrArg (fun z : ℝ => z*P) hke,hX,hZ',hmP,hdP,hP0]
  rcases eq_or_ne u 5 with h5|h5
  · have hZ' := hmZ (hZ5 h5)
    rw [h5] at hX hke
    push_cast at hX hke
    linarith only [hcost,congrArg (fun z : ℝ => z*P) hke,hX,hZ',hmP,hdP,hP0]
  have hu7 : (7:ℝ)≤u := by
    obtain ⟨n,hn⟩ := ho
    exact_mod_cast (show 7≤u by omega)
  have hX7 : 7*X ≤ d*P := by
    rcases le_total X 0 with hneg|hpos
    · linarith only [hneg,mul_pos hd0 hP0]
    exact (mul_le_mul_of_nonneg_right hu7 hpos).trans hX
  have hKP := mul_le_mul_of_nonneg_right
    (show (K:ℝ)≤21*m+2 by exact_mod_cast hK21) hP0.le
  linarith only [hcost,hKP,hX7,hmZ hZ1,hmP,hdP,hP0]

end Stage80
#print axioms Stage80.deep80
#print axioms Stage80.cost80
