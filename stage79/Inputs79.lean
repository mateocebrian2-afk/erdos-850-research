import Obstruction79
import Windows77

namespace Stage79
open Cubic850 Real
set_option maxHeartbeats 1500000

private theorem three79 {n : ℕ} (h : 3≤n) : 4*n<3^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

/-- All arithmetic input for the rectangular tests. The only assumed
    height estimate is d < p. -/
theorem inputs79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hca : c<a) (hdp : d<p) :
    let x := 2^a*p^b+1
    let y : ℕ := 3^(t-u)
    (u+2)*b < d ∧ d<x ∧ 0<y ∧
    (p:ℤ)^b ∣ (x:ℤ)-1 ∧ (x:ℤ)^u*(y:ℤ) ≡ 1 [ZMOD (p:ℤ)^d] ∧
    (u:ℝ)*log x ≤ (d:ℝ)*log p ∧ log y ≤ (t:ℝ)*log 3 := by
  intro x y
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨h2,hbd,_⟩ := extremosFuertes21 hp hq h5 h11 ha hc h6 hb hd hr hu ho ht hx hy hca
  obtain ⟨hr1,_⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc h6 hb (by omega) hr (by omega) hu ho hx hy
  rw [hr1,pow_one] at hx
  have he : x^u*y = 2^c*p^d+1 := by
    unfold x y
    rw [hx,mul_pow,hy,mul_comm _ (3^(t-u)),←mul_assoc,←pow_add,Nat.sub_add_cancel (by omega : u≤t)]
  have hy2 : 2^c<y := lt_of_le_of_lt h2 (three79 (by omega))
  have hx0 : 0<x := by unfold x; omega
  have hxpow : x^u≤p^d := by
    by_contra! hgt
    have H := Nat.mul_lt_mul_of_pos_left hgt (show 0<2^c by positivity)
    have H' := Nat.mul_lt_mul_of_pos_right hy2 (show 0<x^u by positivity)
    rw [mul_comm _ y] at he
    omega
  have hp0 := hp.pos
  have hdx : d<x := by
    have H : p ≤ p^b := by simpa using Nat.pow_le_pow_right hp0 (show 1≤b by omega)
    have H' := Nat.le_mul_of_pos_left (p^b) (show 0<2^a by positivity)
    unfold x
    omega
  refine ⟨hbd,hdx,by unfold y; positivity,?_,?_,?_,?_⟩
  · unfold x
    push_cast
    rw [add_sub_cancel_right]
    exact dvd_mul_left _ _
  · have H : (x:ℤ)^u*(y:ℤ) = 2^c*(p:ℤ)^d+1 := by exact_mod_cast he
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    rw [H,add_sub_cancel_right]
    exact dvd_mul_left _ _
  · have H := Real.log_le_log (show (0:ℝ)<(x:ℝ)^u by positivity)
      (show (x:ℝ)^u ≤ (p:ℝ)^d by exact_mod_cast hxpow)
    rwa [Real.log_pow,Real.log_pow] at H
  · unfold y
    push_cast
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le t u)
      (Real.log_pos (by norm_num)).le

end Stage79

#print axioms Stage79.inputs79
