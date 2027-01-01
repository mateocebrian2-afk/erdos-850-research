import InverseGap66
import MediumPlan68

namespace Stage75
open Real Stage66 Cubic850
set_option maxHeartbeats 0

/-- At height 2^a ≤ p^(b/2) a putative gap of 40*b forces both
    195 ≤ w and u*(b+b/2) ≤ w. The logarithmic estimates follow
    the argument of Stage68.smallBInputs68 with the enlarged height. -/
theorem heightInputs75 (p q a b c d t u : Nat)
    (hp : p.Prime) (hpmin : 970000000000000<p)
    (hq : q.Prime) (hq11 : 11≤q)
    (hb : 6≤b) (hu : 3≤u) (hu15 : u≤15)
    (hgap : 40*b≤d-b*u) (hheight : 2^a≤p^(b/2))
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u)
    (hsmall : 3^t<p^1000) :
    ∃ w : ℝ, 195≤w ∧ w≤1000 ∧ 31*w≤t ∧ w*log p=(t:ℝ)*log 3 ∧
      (t:ℝ)*log 3<(c:ℝ)*log 2+(d:ℝ)*log p ∧
      (c:ℝ)*log 2+(d:ℝ)*log p≤2*(t:ℝ)*log 3 := by
  let w := (t:ℝ)*log 3/log p
  let S := (u:ℝ)*((b+b/2:ℕ):ℝ)
  have hpR : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp0 : 0<(p:ℝ) := by positivity
  have hpl := log_pos hpR
  have hq0 : 0<(q:ℝ) := by exact_mod_cast hq.pos
  have h3p := log_pos (show (1:ℝ)<3 by norm_num)
  have he : w*log p=(t:ℝ)*log 3 := div_mul_cancel₀ _ hpl.ne'
  have hqX : q≤p^(b+b/2) := by
    have H := Nat.mul_le_mul_right (p^b) hheight
    rw [←pow_add,Nat.add_comm (b/2) b] at H
    exact (show q≤2^a*p^b by omega).trans H
  have hqlog := log_le_log hq0 (show (q:ℝ)≤(p:ℝ)^(b+b/2) by exact_mod_cast hqX)
  rw [Real.log_pow] at hqlog
  have hYup : (c:ℝ)*log 2+(d:ℝ)*log p<(t:ℝ)*log 3+(u:ℝ)*log q := by
    have H : 2^c*p^d<3^t*q^u := by omega
    rw [←Real.log_pow,←Real.log_pow,←Real.log_pow,←Real.log_pow,
      ←Real.log_mul (by positivity) (by positivity),←Real.log_mul (by positivity) (by positivity)]
    exact log_lt_log (by positivity) (by exact_mod_cast H)
  have hYlow : (t:ℝ)*log 3<(c:ℝ)*log 2+(d:ℝ)*log p := by
    have hqu : 3≤q^u := (show 3≤q by omega).trans
      (by simpa using Nat.pow_le_pow_right hq.pos (by omega : 1≤u))
    have H : 3^t<2^c*p^d := by
      have hh := Nat.mul_le_mul_left (3^t) hqu
      rw [←hy] at hh
      have H : 0<(3:Nat)^t := by positivity
      omega
    rw [←Real.log_pow,←Real.log_pow,←Real.log_pow,←Real.log_mul (by positivity) (by positivity)]
    exact log_lt_log (by positivity) (by exact_mod_cast H)
  have huq : (u:ℝ)*log q≤S*log p := by
    unfold S
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hqlog (by positivity)
  have hdw : (d:ℝ)<w+S := by
    apply (mul_lt_mul_iff_left₀ hpl).mp
    nlinarith only [hYup,huq,he,show 0≤(c:ℝ)*log 2 by positivity]
  have hns : 195+u*(b+b/2)≤d ∧ 2*(u*(b+b/2))≤d := by
    have h₁ := Nat.mul_le_mul_right (b/2) hu15
    have h₂ := Nat.mul_le_mul_right b hu15
    rw [Nat.mul_comm b u] at hgap
    simp only [Nat.mul_add u b (b/2)]
    omega
  have hgapR : 195+S≤d := by unfold S; exact_mod_cast hns.1
  have hgapS : 2*S≤d := by unfold S; exact_mod_cast hns.2
  have hw195 : 195≤w := by linarith only [hgapR,hdw]
  have hwS : S≤w := by linarith only [hgapS,hdw]
  have hw1000 : w≤1000 := by
    have H := log_lt_log (show (0:ℝ)<3^t by positivity)
      (show (3:ℝ)^t<(p:ℝ)^1000 by exact_mod_cast hsmall)
    rw [Real.log_pow,Real.log_pow] at H
    push_cast at H
    unfold w
    exact (div_le_iff₀ hpl).mpr H.le
  have hpow : (3:ℝ)^31≤p := by
    exact_mod_cast (show (3:Nat)^31≤p by
      exact (by decide : (3:Nat)^31≤970000000000000).trans hpmin.le)
  have hlog31 := log_le_log (by positivity : 0<(3:ℝ)^31) hpow
  rw [Real.log_pow] at hlog31
  push_cast at hlog31
  have htw : 31*w≤t := by
    apply le_of_mul_le_mul_right _ h3p
    linarith only [he,mul_le_mul_of_nonneg_left hlog31 (show 0≤w by linarith only [hw195])]
  have hupper : (c:ℝ)*log 2+(d:ℝ)*log p≤2*(t:ℝ)*log 3 := by
    have h1 := mul_le_mul_of_nonneg_right hwS hpl.le
    nlinarith only [hYup,huq,he,h1]
  exact ⟨w,hw195,hw1000,htw,he,hYlow,hupper⟩

/-- The ternary determinant caps the gap for every b≥6, uniformly
    throughout 2^a ≤ p^(b/2). The ternary alternative remains explicit. -/
theorem height75 (p q a b c d t u : Nat)
    (hp : p.Prime) (hpmin : 970000000000000<p)
    (hq : q.Prime) (hq11 : 11≤q)
    (hb : 6≤b) (hu : 3≤u) (hu15 : u≤15)
    (hcd : c.Coprime d) (hod : Odd d) (h3d : ¬3∣d)
    (hheight : 2^a≤p^(b/2))
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u)
    (htern : 3^t<p^1000 ∨ 3^(33*t)<q^u) :
    d-b*u < 40*b := by
  by_contra! hgap
  rcases htern with hsmall | hlarge
  · obtain ⟨w,hw,hw',htw,he,hYlow,hupper⟩ :=
      heightInputs75 p q a b c d t u hp hpmin hq hq11 hb hu hu15 hgap hheight hx hy hsmall
    obtain ⟨B,hB,ho,hCong⟩ := signedLow67 hy hod hp (by omega)
    exact closeLow67 hB ho h3d hod hcd hCong (by linarith only [hw]) (by omega)
      (by exact_mod_cast (show (0:ℝ)<t by linarith only [hw,htw]))
      (by norm_num : (1:ℝ)≤2) he hYlow hupper (extendedFeasible68 t w hw hw' htw)
  · have H := largeTernHeight66 p q a b c d t u (b/2) hp.one_lt hq.pos hheight hlarge hx hy
    have H' := Nat.mul_le_mul_right (b+b/2) (Nat.mul_le_mul_left 34 hu15)
    omega

end Stage75
#print axioms Stage75.heightInputs75
#print axioms Stage75.height75
