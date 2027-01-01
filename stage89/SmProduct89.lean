import SmInput89
import SmScalar89

namespace Stage89
open Cubic850 Real
set_option maxHeartbeats 2400000

/-- Rational test for a width. An odd u permits even widths close
    to the minimum of the upper quadratic. -/
def SmWindow89 (u b : ℕ) (L : ℝ) : Prop :=
  ∃ (r : ℕ) (C E : ℝ),
    9 ≤ u ∧ 2 ≤ r ∧ r < u ∧ Even r ∧
    0 ≤ C ∧ 0 ≤ E ∧ 0.694 ≤ C*b*10.5 ∧ 3 ≤ E*b ∧
    (u:ℝ)*(u+1)+(r:ℝ)^2 ≤ 3*u*(r:ℝ) ∧
    C*(r*((u:ℝ)+1)+(r:ℝ)^2) + E*((u:ℝ)-r)*(u+1) +
      ((r:ℝ)-1)*r + (1/L)*u*(u+1) < (u:ℝ)*r

private theorem smCriterion89 {p q a b c d t u r : ℕ} {L : ℝ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hca : c < a) (hmax : p ≤ 3^32) (hL : 0 < L)
    (hwin : (u:ℝ) < 2*L ∨ SmWindow89 u b L) :
    (b:ℝ)*u < L*((t:ℝ)*log 3/log p) := by
  let w := (t:ℝ)*log 3/log p
  obtain ⟨hbw,_,hdp,hp10,hlog⟩ := smInput89 h hca hmax
  obtain ⟨hbd,hdx,hy,hx,heq,hX,hY⟩ := smInputs89 h hca hdp
  obtain ⟨hp,_,_,_,_,_,h6,hb,_⟩ := h
  rcases hwin with hshort|hwide
  · have hb' : (0:ℝ)<b := by positivity
    linarith only [mul_lt_mul_of_pos_left hshort hb',mul_le_mul_of_nonneg_left hbw hL.le]
  by_contra! hbad
  obtain ⟨s,C,E,hu,hs,hsu,hes,hc,he,hC,hE,hQ⟩ := hwide
  have hp0 : 0 < log p := by linarith only [hp10]
  have hLw : (t:ℝ)*log 3 ≤ 1/L*b*u*log p := by
    have hh := mul_le_mul_of_nonneg_right hbad hp0.le
    rw [mul_assoc,div_mul_cancel₀ _ hp0.ne'] at hh
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply (le_div_iff₀ hL).mpr
    linarith only [hh]
  obtain ⟨hs',hsu',hdepth,hK,hsum⟩ := smBound89 u b d s _ _ _ C E (1/L)
    hu (Nat.le_of_dvd hb h6) hs hsu hbd hp10 hX (hY.trans hLw) hlog
    hc he (by positivity) (hC.trans (mul_le_mul_of_nonneg_left hp10 (by positivity))) hE hQ
  exact Stage79.obstruction79 p b d u _ _ _ _ hp hb hs' hes hsu' hdepth
    (hK.trans hdx) hy hx heq hsum

/-- The factor 21 is valid when b ≥ 6. -/
theorem smProduct6_89 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hca : c < a) (hmax : p ≤ 3^32) (hb : 6 ≤ b) :
    (b:ℝ)*u < 21*((t:ℝ)*log 3/log p) := by
  apply smCriterion89 h hca hmax (by norm_num)
  rcases lt_or_ge u 42 with hs|hu
  · exact Or.inl (by linarith only [show (u:ℝ) < 42 by exact_mod_cast hs])
  apply Or.inr
  let s := 2*((3*u+4)/8)
  have hs : 2≤s := by unfold s; omega
  have hsu : s<u := by unfold s; omega
  have h₁ : 3*u ≤ 4*s+4 := by unfold s; omega
  have h₂ : 4*s ≤ 3*u+4 := by unfold s; omega
  have h1 : 0.75*(u:ℝ)-1 ≤ s := by
    linarith only [show 3*(u:ℝ) ≤ 4*s+4 by exact_mod_cast h₁]
  have h2 : (s:ℝ) ≤ 0.75*(u:ℝ)+1 := by
    linarith only [show 4*(s:ℝ) ≤ 3*u+4 by exact_mod_cast h₂]
  have hU : (42:ℝ)≤u := by exact_mod_cast hu
  have hB : (6:ℝ)≤b := by exact_mod_cast hb
  refine ⟨s,0.694/63,3/6,by omega,hs,hsu,even_two_mul _,by norm_num,by norm_num,
    by linarith only [hB],by linarith only [hB],?_⟩
  have hu0 : (0:ℝ)≤u := by positivity
  have hsq : ((s:ℝ)-0.75*u)^2≤1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have he := mul_le_mul_of_nonneg_right h1 hu0
  constructor
  · linarith only [hU,he,hsq,mul_le_mul_of_nonneg_right hU hu0]
  · linarith only [hU,h1,he,hsq,sq_nonneg (u:ℝ),mul_le_mul_of_nonneg_right h2 hu0]

/-- The factor 7.5 is valid when b ≥ 12. -/
theorem smProduct12_89 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hca : c < a) (hmax : p ≤ 3^32) (hb : 12 ≤ b) :
    (b:ℝ)*u < 7.5*((t:ℝ)*log 3/log p) := by
  apply smCriterion89 h hca hmax (by norm_num)
  rcases lt_or_ge u 15 with hs|hu
  · exact Or.inl (by linarith only [show (u:ℝ) < 15 by exact_mod_cast hs])
  apply Or.inr
  let s := 2*((5*u+8)/16)
  have hs : 2≤s := by unfold s; omega
  have hsu : s<u := by unfold s; omega
  have h₁ : 5*u ≤ 8*s+8 := by unfold s; omega
  have h₂ : 8*s ≤ 5*u+8 := by unfold s; omega
  have h1 : 0.625*(u:ℝ)-1 ≤ s := by
    linarith only [show 5*(u:ℝ) ≤ 8*s+8 by exact_mod_cast h₁]
  have h2 : (s:ℝ) ≤ 0.625*(u:ℝ)+1 := by
    linarith only [show 8*(s:ℝ) ≤ 5*u+8 by exact_mod_cast h₂]
  have hU : (15:ℝ)≤u := by exact_mod_cast hu
  have hB : (12:ℝ)≤b := by exact_mod_cast hb
  refine ⟨s,0.694/126,3/12,by omega,hs,hsu,even_two_mul _,by norm_num,by norm_num,
    by linarith only [hB],by linarith only [hB],?_⟩
  have hu0 : (0:ℝ)≤u := by positivity
  have hsq : ((s:ℝ)-0.625*u)^2≤1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have he := mul_le_mul_of_nonneg_right h1 hu0
  constructor
  · linarith only [hU,he,hsq,mul_le_mul_of_nonneg_right hU hu0]
  · linarith only [hU,h1,he,hsq,sq_nonneg (u:ℝ),mul_le_mul_of_nonneg_right h2 hu0]

/-- The factor 6 is valid when b ≥ 18. -/
theorem smProduct18_89 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hca : c < a) (hmax : p ≤ 3^32) (hb : 18 ≤ b) :
    (b:ℝ)*u < 6*((t:ℝ)*log 3/log p) := by
  apply smCriterion89 h hca hmax (by norm_num)
  rcases lt_or_ge u 12 with hs|hu
  · exact Or.inl (by linarith only [show (u:ℝ) < 12 by exact_mod_cast hs])
  apply Or.inr
  let s := 2*((23*u+40)/80)
  have hs : 2≤s := by unfold s; omega
  have hsu : s<u := by unfold s; omega
  have h₁ : 23*u ≤ 40*s+40 := by unfold s; omega
  have h₂ : 40*s ≤ 23*u+40 := by unfold s; omega
  have h1 : 0.575*(u:ℝ)-1 ≤ s := by
    linarith only [show 23*(u:ℝ) ≤ 40*s+40 by exact_mod_cast h₁]
  have h2 : (s:ℝ) ≤ 0.575*(u:ℝ)+1 := by
    linarith only [show 40*(s:ℝ) ≤ 23*u+40 by exact_mod_cast h₂]
  have hU : (12:ℝ)≤u := by exact_mod_cast hu
  have hB : (18:ℝ)≤b := by exact_mod_cast hb
  refine ⟨s,0.694/189,3/18,by omega,hs,hsu,even_two_mul _,by norm_num,by norm_num,
    by linarith only [hB],by linarith only [hB],?_⟩
  have hu0 : (0:ℝ)≤u := by positivity
  have hsq : ((s:ℝ)-0.575*u)^2≤1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have he := mul_le_mul_of_nonneg_right h1 hu0
  constructor
  · linarith only [hU,he,hsq,mul_le_mul_of_nonneg_right hU hu0]
  · linarith only [hU,h1,he,hsq,sq_nonneg (u:ℝ),mul_le_mul_of_nonneg_right h2 hu0]

/-- The factor 5 is valid when b ≥ 30. -/
theorem smProduct30_89 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hca : c < a) (hmax : p ≤ 3^32) (hb : 30 ≤ b) :
    (b:ℝ)*u < 5*((t:ℝ)*log 3/log p) := by
  apply smCriterion89 h hca hmax (by norm_num)
  rcases lt_or_ge u 10 with hs|hu
  · exact Or.inl (by linarith only [show (u:ℝ) < 10 by exact_mod_cast hs])
  apply Or.inr
  let s := 2*((11*u+20)/40)
  have hs : 2≤s := by unfold s; omega
  have hsu : s<u := by unfold s; omega
  have h₁ : 11*u ≤ 20*s+20 := by unfold s; omega
  have h₂ : 20*s ≤ 11*u+20 := by unfold s; omega
  have h1 : 0.55*(u:ℝ)-1 ≤ s := by
    linarith only [show 11*(u:ℝ) ≤ 20*s+20 by exact_mod_cast h₁]
  have h2 : (s:ℝ) ≤ 0.55*(u:ℝ)+1 := by
    linarith only [show 20*(s:ℝ) ≤ 11*u+20 by exact_mod_cast h₂]
  have hU : (10:ℝ)≤u := by exact_mod_cast hu
  have hB : (30:ℝ)≤b := by exact_mod_cast hb
  refine ⟨s,0.694/315,3/30,by omega,hs,hsu,even_two_mul _,by norm_num,by norm_num,
    by linarith only [hB],by linarith only [hB],?_⟩
  have hu0 : (0:ℝ)≤u := by positivity
  have hsq : ((s:ℝ)-0.55*u)^2≤1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have he := mul_le_mul_of_nonneg_right h1 hu0
  constructor
  · linarith only [hU,he,hsq,mul_le_mul_of_nonneg_right hU hu0]
  · linarith only [hU,h1,he,hsq,sq_nonneg (u:ℝ),mul_le_mul_of_nonneg_right h2 hu0]

/-- The factor 4.5 is valid when b ≥ 60. -/
theorem smProduct60_89 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hca : c < a) (hmax : p ≤ 3^32) (hb : 60 ≤ b) :
    (b:ℝ)*u < 4.5*((t:ℝ)*log 3/log p) := by
  apply smCriterion89 h hca hmax (by norm_num)
  rcases lt_or_ge u 9 with hs|hu
  · exact Or.inl (by linarith only [show (u:ℝ) < 9 by exact_mod_cast hs])
  apply Or.inr
  let s := 2*((1*u+2)/4)
  have hs : 2≤s := by unfold s; omega
  have hsu : s<u := by unfold s; omega
  have h₁ : 1*u ≤ 2*s+1 := by unfold s; omega
  have h₂ : 2*s ≤ 1*u+2 := by unfold s; omega
  have h1 : 0.5*(u:ℝ)-0.5 ≤ s := by
    linarith only [show 1*(u:ℝ) ≤ 2*s+1 by exact_mod_cast h₁]
  have h2 : (s:ℝ) ≤ 0.5*(u:ℝ)+1 := by
    linarith only [show 2*(s:ℝ) ≤ 1*u+2 by exact_mod_cast h₂]
  have hU : (9:ℝ)≤u := by exact_mod_cast hu
  have hB : (60:ℝ)≤b := by exact_mod_cast hb
  refine ⟨s,0.694/630,3/60,by omega,hs,hsu,even_two_mul _,by norm_num,by norm_num,
    by linarith only [hB],by linarith only [hB],?_⟩
  have hu0 : (0:ℝ)≤u := by positivity
  have hsq : ((s:ℝ)-0.5*u)^2≤1 := by
      have hlow : 0.5*(u:ℝ)-1 ≤ s := by linarith only [h1]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hlow) (sub_nonneg.mpr h2)]
  have he := mul_le_mul_of_nonneg_right h1 hu0
  constructor
  · linarith only [hU,he,hsq,mul_le_mul_of_nonneg_right hU hu0]
  · linarith only [hU,h1,he,hsq,sq_nonneg (u:ℝ),mul_le_mul_of_nonneg_right h2 hu0]

end Stage89
#print axioms Stage89.smProduct6_89
#print axioms Stage89.smProduct12_89
#print axioms Stage89.smProduct18_89
#print axioms Stage89.smProduct30_89
#print axioms Stage89.smProduct60_89
