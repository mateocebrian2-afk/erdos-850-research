import Product91

namespace Stage91
set_option maxHeartbeats 3000000

/- In central coordinates X=x+1, Y=y+1 this is
   X^8 - 14 X^6 + (28 X^5 - 56 X^3 - 36 X) Y + (70 X^2 + 7) Y^2.
   Its expansion at y=0 is positive for x>0. -/
private def d6 (x : ℕ) :=
  28*x^5 + 140*x^4 + 224*x^3 + 252*x^2 + 216*x + 90

private def b6 (x : ℕ) := 70*(x+1)^2 + 7

def form6 (x y : ℕ) :=
  x^6*(x^2 + 8*x + 14) + y*(d6 x + y*b6 x)

/-- A factor of 2 absorbs the possible common divisor of the endpoints,
    without assuming any parity condition on the two triples. -/
theorem formDvd6 {x y e : ℕ} (hd : ∀ i : ℕ, i ≤ 2 → y+i ∣ e*(x+i)^6) :
    y*(y+1)*(y+2) ∣ 2*e*form6 x y := by
  have hl : y ∣ e*form6 x y := by
    rw [form6,mul_add,←mul_assoc]
    exact dvd_add (dvd_mul_of_dvd_left (hd 0 (by decide)) _)
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have hr : y+2 ∣ e*form6 x y := by
    have ht : y+2 ∣ (4*x)*(e*(x+2)^6) + (y+2)*(e*(2*b6 x)) :=
      dvd_add (dvd_mul_of_dvd_right (hd 2 (by decide)) _) (dvd_mul_right _ _)
    apply (Nat.dvd_add_left ht).mp
    rw [show e*form6 x y + ((4*x)*(e*(x+2)^6) + (y+2)*(e*(2*b6 x))) =
      (x^2+2)*(e*(x+2)^6) + (y+2)*(e*(d6 x + y*b6 x)) by unfold form6 d6 b6; ring]
    exact dvd_add (dvd_mul_of_dvd_right (hd 2 (by decide)) _) (dvd_mul_right _ _)
  have hm : y+1 ∣ e*form6 x y := by
    have ht : y+1 ∣ 14*(e*(x+1)^6) + (y+1)*(e*b6 x) :=
      dvd_add (dvd_mul_of_dvd_right (hd 1 (by decide)) _) (dvd_mul_right _ _)
    apply (Nat.dvd_add_left ht).mp
    rw [show e*form6 x y + (14*(e*(x+1)^6) + (y+1)*(e*b6 x)) =
      (x+1)^2*(e*(x+1)^6) + (y+1)*(e*(d6 x + y*b6 x)) by unfold form6 d6 b6; ring]
    exact dvd_add (dvd_mul_of_dvd_right (hd 1 (by decide)) _) (dvd_mul_right _ _)
  have hg : Nat.gcd y (y+2) ∣ 2 :=
    (Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)
  have hc : (y*(y+2)).Coprime (y+1) :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right y)).mul_left
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (y+1))).symm
  rw [mul_right_comm,mul_assoc 2]
  apply hc.mul_dvd_of_dvd_of_dvd _ (dvd_mul_of_dvd_right hm _)
  rw [← Nat.gcd_mul_lcm]
  exact mul_dvd_mul hg (Nat.lcm_dvd hl hr)

private theorem formUpper6 (x y : ℕ) :
    form6 x y ≤ (x+1)^8 + 28*(x+1)^5*(y+1) + (70*(x+1)^2+7)*(y+1)^2 := by
  unfold form6 d6 b6
  ring_nf
  omega

private theorem scalar6 {X Y e : ℕ} (hx : 4 ≤ X) (hy : 0 < Y) (he : 0 < e)
    (hf : Y^3 ≤ 2*e*(X^8 + 28*X^5*Y + (70*X^2+7)*Y^2)+Y) :
    Y^3 < 262144*X^8*e^3 := by
  by_contra! h
  have hx0 : 0 < X := by omega
  have hx2 : 16 ≤ X^2 := Nat.pow_le_pow_left hx 2
  have h1 : 160*X^2*e ≤ Y := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    apply le_trans _ h
    linarith only [Nat.mul_le_mul_right (X^6*e^3) hx2,show 0 ≤ X^6*e^3 by omega]
  have h2 : 4096*X^5*e ≤ Y^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [←pow_mul,show 2*3=3*2 by decide,pow_mul]
    apply le_trans _ (Nat.pow_le_pow_left h 2)
    have hxe : X^15*e^3 ≤ X^16*e^6 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right hx0 (by decide)) (Nat.pow_le_pow_right he (by decide))
    linarith only [hxe]
  have h3 : 262144*X^8*e ≤ Y^3 :=
    (Nat.mul_le_mul_left _ (show e ≤ e^3 by simpa using Nat.pow_le_pow_right he (by decide : 1 ≤ 3))).trans h
  have h4 : Y ≤ e*X^5*Y := Nat.le_mul_of_pos_left _ (by positivity)
  have hy3 : 0 < Y^3 := by positivity
  linarith only [hf,h3,h4,hy3,Nat.mul_le_mul_right (Y^2) h1,Nat.mul_le_mul_right Y h2,
    Nat.mul_le_mul_right (e*Y^2) hx2]

/-- At exponent six the central height is less than 64 times the
    common multiplier times the lower height to the power 8/3. -/
theorem six91 {x y e : ℕ} (hx : 0 < x) (hxy : x < y) (he : 0 < e)
    (hd : ∀ i : ℕ, i ≤ 2 → y+i ∣ e*(x+i)^6) :
    (y+1)^3 < 262144*(x+1)^8*e^3 := by
  have hy : 0 < y := hx.trans hxy
  by_cases hs : x ≤ 2
  · have hl : y ≤ e*x^6 := Nat.le_of_dvd (by positivity) (hd 0 (by decide))
    have hh : y ≤ e*64 := hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 6))
    have hh' : y+1 ≤ 65*e := by omega
    apply lt_of_le_of_lt (Nat.pow_le_pow_left hh' 3)
    rw [mul_pow]
    apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
    have ht := Nat.pow_le_pow_left (show 2 ≤ x+1 by omega) 8
    omega
  have hp : 0 < form6 x y := by unfold form6; positivity
  have hl := (Nat.le_of_dvd (by positivity) (formDvd6 hd)).trans
    (Nat.mul_le_mul_left (2*e) (formUpper6 x y))
  apply scalar6 (by omega) (by omega) he
  rw [show (y+1)^3 = y*(y+1)*(y+2)+(y+1) by ring]
  exact Nat.add_le_add_right hl _

end Stage91
#print axioms Stage91.formDvd6
#print axioms Stage91.six91
