import Growth90

namespace Stage91
open Stage90
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

private theorem combineEven91 {x y e : ℤ} (h : y ∣ e*x^5) (A B C D : ℤ) :
    2*y^3 ∣ e^3 * (2*(x^15*A + x^10*y*B + x^5*y^2*C + y^3*D)) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k^3*A + e*k^2*B + e^2*k*C + e^3*D,?_⟩
  calc
    _ = 2*((e*x^5)^3*A + e*(e*x^5)^2*y*B + e^2*(e*x^5)*y^2*C + e^3*y^3*D) := by ring
    _ = _ := by rw [hk]; ring

/-- At an even endpoint the four coefficient polynomials of the local
    expansion in Stage 90 are even after x = 2a and y = 2b. -/
private theorem leftEven91 {x y e : ℤ} (hx : 2 ∣ x) (hy : 2 ∣ y) (h : y ∣ e*x^5) :
    2*y^3 ∣ e^3 * growthForm90 (x+1) (y+1) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  have H := combineEven91 h
    (-26*a^2 - 221*a - 374)
    (-51680*a^4 - 247520*a^3 - 396032*a^2 - 334152*a - 116688)
    (1827840*a^8 + 11880960*a^7 + 28712320*a^6 + 48231040*a^5 + 64567360*a^4 + 73513440*a^3 + 62311392*a^2 + 32078592*a + 8019648)
    (224040960*a^10 - 186700800*a^9*b + 746803200*a^9 - 840153600*a^8*b + 1132651520*a^8 - 1960358400*a^7*b + 609889280*a^7 + 178214400*a^6*b^2 - 2495001600*a^6*b - 423754240*a^6 + 534643200*a^5*b^2 - 1647493120*a^5*b - 748500480*a^5 + 653452800*a^4*b^2 - 435635200*a^4*b - 392071680*a^4 + 31824000*a^3*b^3 + 511305600*a^3*b^2 + 182599040*a^3*b - 34369920*a^3 - 66096000*a^2*b^4 - 183600000*a^2*b^3 - 30409600*a^2*b^2 + 17919360*a^2*b - 2467584*a^2 + 60588000*a*b^5 + 176256000*a*b^4 + 187761600*a*b^3 + 116633600*a*b^2 + 38817120*a*b + 4582656*a + 30294000*b^5 + 99912000*b^4 + 127168800*b^3 + 80356160*b^2 + 25161840*b + 3089664)
  convert H using 1
  unfold growthForm90
  ring

private theorem rightEven91 {x y e : ℤ} (hx : 2 ∣ x) (hy : 2 ∣ y) (h : y ∣ e*x^5) :
    2*y^3 ∣ e^3 * growthForm90 (x-1) (y-1) := by
  have hneg : -y ∣ e*(-x)^5 := by
    rw [show e*(-x)^5 = -(e*x^5) by ring,neg_dvd,dvd_neg]
    exact h
  have H := leftEven91 (dvd_neg.mpr hx) (dvd_neg.mpr hy) hneg
  have hsign (a b : ℤ) : growthForm90 (-a) (-b) = -growthForm90 a b := by
    unfold growthForm90
    ring
  have hF : growthForm90 (-x+1) (-y+1) = -growthForm90 (x-1) (y-1) := by
    rw [show -x+1=-(x-1) by ring, show -y+1=-(y-1) by ring, hsign]
  rw [hF, show 2*(-y)^3 = -(2*y^3) by ring, mul_neg,neg_dvd,dvd_neg] at H
  exact H

private theorem joinOdd91 {y : ℕ} {f : ℤ} (hy : ¬2 ∣ y)
    (h0 : (y:ℤ)^3 ∣ f) (h1 : ((y:ℤ)+1)^3 ∣ f) (h2 : ((y:ℤ)+2)^3 ∣ f) :
    ((y:ℤ)*(y+1)*(y+2))^3 ∣ f := by
  have a : y^3 ∣ f.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr h0
  have b : (y+1)^3 ∣ f.natAbs := by
    have hh : (((y+1:ℕ):ℤ))^3 ∣ f := by push_cast; exact h1
    simpa using Int.natAbs_dvd_natAbs.mpr hh
  have c : (y+2)^3 ∣ f.natAbs := by
    have hh : (((y+2:ℕ):ℤ))^3 ∣ f := by push_cast; exact h2
    simpa using Int.natAbs_dvd_natAbs.mpr hh
  have h01 := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right y)
  have h12 := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (y+1))
  have h02 : Nat.Coprime y (y+2) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega)))
  have hb : (y*(y+1)*(y+2))^3 ∣ f.natAbs := by
    rw [mul_pow]
    apply ((h02.mul_left h12).pow 3 3).mul_dvd_of_dvd_of_dvd _ c
    rw [mul_pow]
    exact (h01.pow 3 3).mul_dvd_of_dvd_of_dvd a b
  have he : (((y*(y+1)*(y+2):ℕ):ℤ))^3 ∣ f := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact hb
  push_cast at he
  exact he

private theorem joinEven91 {y : ℕ} {f : ℤ} (hy : 0 < y) (h : 2 ∣ y)
    (h0 : 2*(y:ℤ)^3 ∣ f) (h1 : ((y:ℤ)+1)^3 ∣ f) (h2 : 2*((y:ℤ)+2)^3 ∣ f) :
    ((y:ℤ)*(y+1)*(y+2))^3 ∣ 4*f := by
  obtain ⟨g,hg⟩ := (dvd_mul_right (2:ℤ) ((y:ℤ)^3)).trans h0
  rw [hg] at h0 h1 h2 ⊢
  have ha := Int.dvd_of_mul_dvd_mul_left (by decide : (2:ℤ) ≠ 0) h0
  have hc := Int.dvd_of_mul_dvd_mul_left (by decide : (2:ℤ) ≠ 0) h2
  have hb : ((y:ℤ)+1)^3 ∣ g := by
    have hcop : Nat.Coprime (y+1) 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
    have hh : (((y+1:ℕ):ℤ))^3 ∣ 2*g := by push_cast; exact h1
    have hnat := Int.natAbs_dvd_natAbs.mpr hh
    rw [Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul] at hnat
    have hi : (((y+1:ℕ):ℤ))^3 ∣ g := by
      apply Int.natAbs_dvd_natAbs.mp
      rw [Int.natAbs_pow, Int.natAbs_natCast]
      exact (hcop.pow_left 3).dvd_of_dvd_mul_left hnat
    push_cast at hi
    exact hi
  rw [show 4*(2*g) = 8*g by ring]
  exact join90 hy ha hb hc

/-- The extra factor two at the even endpoints saves one factor two in
    the common denominator. For odd endpoints there is no loss at all. -/
theorem joinFour91 {x y e : ℕ} (hy : 0 < y)
    (hd : ∀ i : ℕ, i≤2 → y+i ∣ e*(x+i)^5) (h2 : 2∣y → 2∣x) :
    ((y:ℤ)*(y+1)*(y+2))^3 ∣ 4*((e:ℤ)^3*growthForm90 ((x:ℤ)+1) ((y:ℤ)+1)) := by
  have ha : (y:ℤ) ∣ (e:ℤ)*(x:ℤ)^5 := by exact_mod_cast hd 0 (by decide)
  have hc : (y:ℤ)+2 ∣ (e:ℤ)*((x:ℤ)+2)^5 := by exact_mod_cast hd 2 (by decide)
  have hb := centerForm90 (x:=(x:ℤ)+1) (y:=(y:ℤ)+1) (e:=(e:ℤ))
    (by exact_mod_cast hd 1 (by decide))
  by_cases h : 2∣y
  · have hx : (2:ℤ) ∣ (x:ℤ) := by exact_mod_cast h2 h
    have hy' : (2:ℤ) ∣ (y:ℤ) := by exact_mod_cast h
    have hr := rightEven91 (dvd_add hx (dvd_refl _)) (dvd_add hy' (dvd_refl _)) hc
    rw [show (x:ℤ)+2-1=x+1 by ring, show (y:ℤ)+2-1=y+1 by ring] at hr
    exact joinEven91 hy h (leftEven91 hx hy' ha) hb hr
  have hr := rightForm90 hc
  rw [show (x:ℤ)+2-1=x+1 by ring, show (y:ℤ)+2-1=y+1 by ring] at hr
  exact dvd_mul_of_dvd_right (joinOdd91 h (leftForm90 ha) hb hr) _

private theorem scalarEven91 {X Y J f : ℤ} (hx : 2^27 ≤ X) (hxy : X^2 ≤ Y)
    (hJ : 0 < J) (hf : 0 < f) (hu : Y*f < 1893375*X*J)
    (hd : J ∣ 4*(3^3*f)) : 2*J = 8*3^3*f := by
  have hx0 : 0 ≤ X := by omega
  have hy0 : 0 ≤ Y := (sq_nonneg _).trans hxy
  have hlim : 4*(3^3*f) < 2*J := by
    have hbound : 4*3^3*1893375*X ≤ 2*Y := by
      linarith only [hxy,hx0,mul_le_mul_of_nonneg_right hx hx0]
    apply lt_of_mul_lt_mul_left _ hy0
    linarith only [hu,mul_le_mul_of_nonneg_right hbound hJ.le]
  obtain ⟨q,hq⟩ := hd
  have hpos : 0 < J*q := by rw [← hq]; positivity
  rw [hq,mul_comm (2:ℤ)] at hlim
  have hq0 : 0 < q := by
    by_contra! h
    exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos hJ.le h)
  have hq2 := lt_of_mul_lt_mul_left hlim hJ.le
  rw [show q=1 by omega,mul_one] at hq
  rw [←hq]
  ring

/-- At height 2^27 or higher and common excess three, the only possible
    positive integer quotient of four times the form by the cube is one. -/
theorem even91 {x y e : ℕ} (hx : 2^27 ≤ x+1) (hxy : (x+1)^2 ≤ y+1) (he : e=3)
    (hd : ∀ i : ℕ, i≤2 → y+i ∣ e*(x+i)^5) (h2 : 2∣y → 2∣x) :
    2*((y:ℤ)*(y+1)*(y+2))^3 = 8*(e:ℤ)^3*growthForm90 ((x:ℤ)+1) ((y:ℤ)+1) := by
  have hx' : (2:ℤ) ≤ x+1 := by omega
  have hxy' : ((x:ℤ)+1)^2 ≤ y+1 := by exact_mod_cast hxy
  have hy : 0 < y := by nlinarith
  have hy' : (0:ℤ) < y := by omega
  have he' : (e:ℤ) = 3 := by omega
  let f := growthForm90 ((x:ℤ)+1) ((y:ℤ)+1)
  let J := ((y:ℤ)*(y+1)*(y+2))^3
  have hJ : 0 < J := by unfold J; positivity
  have hf : 0 < f := positiveForm90 hx' hxy'
  have hu := boundForm90 hx' hxy'
  rw [show (y:ℤ)+1-1=y by ring,show (y:ℤ)+1+1=y+2 by ring] at hu
  change ((y:ℤ)+1)*f < 1893375*((x:ℤ)+1)*J at hu
  have hdiv : J ∣ 4*((e:ℤ)^3*f) := joinFour91 hy hd h2
  rw [he'] at hdiv ⊢
  exact scalarEven91 (by exact_mod_cast hx) hxy' hJ hf hu hdiv

end Stage91
#print axioms Stage91.joinFour91
#print axioms Stage91.even91
