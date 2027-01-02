import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ExternalFiveA1WeightedSubspace

-- Weighted coefficient of the two-logarithm form.
theorem padic_weight {c d L L3 H : ℝ} (hL : 0<L) (h3 : 1<L3)
    (hH : 0<H) (hd : c*L3+d*L<H) :
    c/L+d/L3<H/L := by
  have hp : (c/L+d/L3)*(L*L3)=c*L3+d*L := by
    field_simp
  have hq : (H/L)*(L*L3)=H*L3 := by field_simp
  apply (mul_lt_mul_right (show 0<L*L3 by positivity)).mp
  rw [hp,hq]
  nlinarith [mul_pos hH (sub_pos.mpr h3)]

-- Each weighted real coefficient is at most H/log C by the exact size equations.
theorem real_weights {u v c d e f L2 L3 L R H : ℝ}
    (hL : 0<L) (h2 : 0<L2) (h3 : 0<L3)
    (hu : 0≤u) (hv : 0≤v) (hc : 0≤c) (hd : 0≤d)
    (he : 0≤e) (hf : 0≤f)
    (hH : H=v*L2+R) (hR : u*L2+e*L3+f*L≤R)
    (hLeft : c*L3+d*L≤H) :
    (v+u)*L2≤H ∧ |c-e| * L3≤H ∧ |d-f| * L≤H := by
  have he3 : e*L3≤H := by nlinarith
  have hc3 : c*L3≤H := by nlinarith
  have hfL : f*L≤H := by nlinarith
  have hdL : d*L≤H := by nlinarith
  refine ⟨by nlinarith,?_,?_⟩
  · have hce : |(c-e)*L3|≤H := abs_le.mpr ⟨by nlinarith [mul_nonneg he h3.le,mul_nonneg hc h3.le],by nlinarith [mul_nonneg he h3.le,mul_nonneg hc h3.le]⟩
    simpa [abs_mul,abs_of_nonneg h3.le] using hce
  · have hdf : |(d-f)*L|≤H := abs_le.mpr ⟨by nlinarith [mul_nonneg hd hL.le,mul_nonneg hf hL.le],by nlinarith [mul_nonneg hd hL.le,mul_nonneg hf hL.le]⟩
    simpa [abs_mul,abs_of_nonneg hL.le] using hdf

theorem matveev_constant :
    (16:ℚ)/6*3^3*9*5*16^4*(9/2)<10^9 := by norm_num

theorem ratio_cutoff {Y z ell V R : ℝ}
    (hy : Y=(10:ℝ)^14*z^2) (hz : 1≤z) (hell : 0≤ell)
    (hlog : ell≤(168/5:ℝ)+2*(z-1))
    (hv : V<1600*(10+ell)^2)
    (hr : R<1+(10:ℝ)^12*(2+ell))
    (hY : Y≤V+R) : False := by
  have h1 : 2+ell≤36*z := by nlinarith
  have h2 : 10+ell≤44*z := by nlinarith
  have h2sq : (10+ell)^2≤(44*z)^2 := by gcongr
  have h3 := mul_le_mul_of_nonneg_left h2sq (show 0≤(1600:ℝ) by norm_num)
  have hz2 : z≤z^2 := by nlinarith
  norm_num at hy h3
  nlinarith

theorem v_ratio_constant {ell V : ℝ} (he : 0≤ell) (hlog : ell<34)
    (hv : V<1600*(10+ell)^2) : V<4000000 := by
  have hs : (10+ell)^2≤(44:ℝ)^2 := by gcongr <;> linarith
  norm_num at hs
  nlinarith

theorem determinant_ratio {H R J v L : ℝ}
    (hR : 0<R) (hL : 0<L) (hv0 : 0≤v)
    (h : H≤v+R) (hr : 2*L≤R) (hv : v<4000000*L)
    (hJ : J*R<36*H) : J<100000000 := by
  have h1 : v<2000000*R := by linarith
  have h2 : J*R<100000000*R := by linarith
  exact (mul_lt_mul_right hR).mp h2

theorem absolute_cofactor {m L v g J : ℝ} (hL : 0<L) (hv0 : 0<v)
    (hg : 0<g) (hm : 0<m) (hJ0 : 0<J)
    (hv : v<4000000*L) (hJ : J<100000000)
    (hpack : (m*L)^3<81*g*J*v^2) :
    m^3*v<6*(10:ℝ)^29*g := by
  have h1 := mul_lt_mul_of_pos_right hpack hv0
  have hv3 : v^3<(4000000*L)^3 := by gcongr
  have h2 := mul_lt_mul_of_pos_left hv3 (show 0<81*g*J by positivity)
  have h3 := mul_lt_mul_of_pos_left hJ
    (show 0<81*g*(4000000*L)^3 by positivity)
  have hp : L^3*(m^3*v)<L^3*(6*(10:ℝ)^29*g) := by
    have hpos : 0<g*L^3 := by positivity
    norm_num
    nlinarith
  exact (mul_lt_mul_left (show 0<L^3 by positivity)).mp hp

-- For p>=1, a positive p-th root of 1+theta differs from 1 by at most theta.
theorem positive_root_error {x theta : ℝ} {p : ℕ}
    (hp : 1≤p) (hx : 0<x) (ht : 0<theta)
    (he : x^p=1+theta) : 1<x ∧ x-1≤theta := by
  have hx1 : 1<x := by
    by_contra hn
    have hxle : x≤1 := le_of_not_gt hn
    have hpow : x^p≤(1:ℝ)^p := by gcongr
    simp only [one_pow] at hpow
    linarith
  have hxp : x^1≤x^p := by gcongr <;> linarith
  simp only [pow_one] at hxp
  exact ⟨hx1,by linarith⟩

theorem reciprocal_root_error {x theta : ℝ}
    (hx : 1<x) (h : x-1≤theta) :
    0<1-1/x ∧ 1-1/x≤theta := by
  have hx0 : 0<x := by linarith
  have h1 : 1/x<1 := (div_lt_iff₀ hx0).mpr (by linarith)
  have h2 : 1-1/x≤x-1 := by
    apply (mul_le_mul_right hx0).mp
    have hm : (1/x)*x=1 := by field_simp
    nlinarith [sq_nonneg (x-1)]
  exact ⟨by linarith, h2.trans h⟩

-- The two-dimensional S-adic product is bounded by 12/C.
theorem subspace_product {P Q C R err : ℝ}
    (hP : 0<P) (hQ : 0<Q) (hC : 0<C) (hR : 0<R)
    (hQP : Q≤2*P) (hR2 : C^2≤R)
    (he : 0<err) (herr : err<6/R) :
    Q/P*C*err<12/C := by
  have h1 : Q/P≤2 := (div_le_iff₀ hP).2 hQP
  have h2 : C*err<6/C := by
    have heR : err*R<6 := (lt_div_iff₀ hR).1 herr
    have heC := mul_le_mul_of_nonneg_left hR2 he.le
    apply (lt_div_iff₀ hC).2
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right h1 (show 0≤C*err by positivity)
  calc
    Q/P*C*err = Q/P*(C*err) := by ring
    _ ≤ 2*(C*err) := h3
    _ < 2*(6/C) := mul_lt_mul_of_pos_left h2 (by norm_num)
    _ = 12/C := by ring

theorem height_log_bound {L H X : ℝ}
    (hL : 0<L) (hH : H<(10:ℝ)^14*L)
    (hX : X<2*L+2*H) :
    X<3*(10:ℝ)^14*L := by nlinarith

-- On a rational line, primitive positive points coincide.
theorem primitive_ratio_unique {p q p' q' : ℕ}
    (hq : 0<q) (hq' : 0<q')
    (hc : p.Coprime q) (hc' : p'.Coprime q')
    (heq : p*q'=p'*q) :
    p=p' ∧ q=q' := by
  have hpd : p∣p'*q := ⟨q',heq.symm⟩
  have hpd' : p'∣p*q' := ⟨q,heq⟩
  have hpp : p∣p' := hc.dvd_of_dvd_mul_right hpd
  have hpp' : p'∣p := hc'.dvd_of_dvd_mul_right hpd'
  have he : p=p' := Nat.dvd_antisymm hpp hpp'
  have hqcd : q∣p*q' := ⟨p',by rw [heq,mul_comm p' q]⟩
  have hqcd' : q'∣p'*q := ⟨p,by rw [←heq,mul_comm p q']⟩
  have hqq : q∣q' := hc.symm.dvd_of_dvd_mul_left hqcd
  have hqq' : q'∣q := hc'.symm.dvd_of_dvd_mul_left hqcd'
  exact ⟨he,Nat.dvd_antisymm hqq hqq'⟩

#print axioms padic_weight
#print axioms real_weights
#print axioms matveev_constant
#print axioms ratio_cutoff
#print axioms v_ratio_constant
#print axioms determinant_ratio
#print axioms absolute_cofactor
#print axioms positive_root_error
#print axioms reciprocal_root_error
#print axioms subspace_product
#print axioms height_log_bound
#print axioms primitive_ratio_unique
end ExternalFiveA1WeightedSubspace
