import Obstruction79
import Small89

namespace Stage89
open Cubic850 Real
set_option maxHeartbeats 1500000

private theorem smThree89 {n : ℕ} (h : 3≤n) : 4*n<3^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

/-- All arithmetic input for the rectangular tests. The only assumed
    height estimate is d < p^3. -/
theorem smInputs89 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hca : c<a) (hdp : d<p^3) :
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
  have hy2 : 2^c<y := lt_of_le_of_lt h2 (smThree89 (by omega))
  have hx0 : 0<x := by unfold x; omega
  have hxpow : x^u≤p^d := by
    by_contra! hgt
    have H := Nat.mul_lt_mul_of_pos_left hgt (show 0<2^c by positivity)
    have H' := Nat.mul_lt_mul_of_pos_right hy2 (show 0<x^u by positivity)
    rw [mul_comm _ y] at he
    omega
  have hp0 := hp.pos
  have hdx : d<x := by
    have H : p^3 ≤ p^b := Nat.pow_le_pow_right hp0 (show 3≤b by omega)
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

/-- The order bound at w < 6250 supplies p ≥ 40000. The degree estimate
    is therefore strong enough for d < p^3 and the logarithmic test. -/
theorem smInput89 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hca : c < a) (hmax : p ≤ 3^32) :
    let w := (t:ℝ)*log 3/log p
    2*(b:ℝ) ≤ w ∧ w < 1260 ∧ d < p^3 ∧ 10.5 ≤ log p ∧ log d ≤ 3*log p := by
  let w := (t:ℝ)*log 3/log p
  have hw := (smBase89 H hca hmax).1
  obtain ⟨hw1,_,_,_,hd,_⟩ := smallBounds89 H hca hmax
  have h5 : 5 ≤ p := H.2.2.1
  have hP := log_pos (show (1:ℝ)<p by exact_mod_cast (show 1<p by omega))
  have he : w*log p=(t:ℝ)*log 3 := div_mul_cancel₀ _ hP.ne'
  have h40 := Stage87.floor87 H (by linarith only [hw1] : w < 6250) he
  have hp3 : d < p^3 := hd.trans_le
    ((by decide : 31000000000000 ≤ (40000:ℕ)^3).trans (Nat.pow_le_pow_left h40 _))
  have h10 : 10.5 ≤ log p := by
    have hpow : (2:ℕ)^61 ≤ p^4 :=
      (by decide : (2:ℕ)^61 ≤ 40000^4).trans (Nat.pow_le_pow_left h40 _)
    have hlog := log_le_log (by norm_num : (0:ℝ) < 2^61)
      (by exact_mod_cast hpow : (2:ℝ)^61 ≤ (p:ℝ)^4)
    rw [Real.log_pow,Real.log_pow] at hlog
    push_cast at hlog
    linarith only [hlog,log_two_gt_d9]
  have hd0 : 5≤d := H.2.2.2.2.2.2.2.2.1
  have hdp := log_le_log (by exact_mod_cast (show 0<d by omega) : (0:ℝ)<d)
    (by exact_mod_cast hp3.le : (d:ℝ) ≤ (p:ℝ)^3)
  rw [Real.log_pow] at hdp
  push_cast at hdp
  exact ⟨hw,hw1,hp3,h10,hdp⟩

end Stage89
#print axioms Stage89.smInputs89
#print axioms Stage89.smInput89
