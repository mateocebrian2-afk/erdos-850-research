import Product91

namespace Stage91
set_option maxHeartbeats 3000000

/- With X=x+1 and Y=y+1 the central polynomial is
   X^9 - 18 X^7 + (42 X^6 - 126 X^4 - 162 X^2 - 10)Y + (210 X^3 + 63 X)Y^2.
   Its expansion at Y=1 has only positive coefficients in x and y. -/
private def d7 (x : ℕ) :=
  21*x^6 + 126*x^5 + 252*x^4 + 378*x^3 + 486*x^2 + 405*x + 145

private def b7 (x : ℕ) := 210*(x+1)^3 + 63*(x+1)

def form7 (x y : ℕ) :=
  x^7*((x+3)*(x+6)) + y*(2*d7 x + y*b7 x)

private theorem consecutive7 {g x : ℕ} (h : g ∣ 2) : g ∣ x*(x+1) :=
  h.trans (even_iff_two_dvd.mp (Nat.even_mul_succ_self x))

private theorem endpoints7 {x y e : ℕ}
    (h0 : y ∣ e*x^7) (h2 : y+2 ∣ e*(x+2)^7) :
    y*(y+2) ∣ e*form7 x y := by
  let g := Nat.gcd y (y+2)
  have hg : g ∣ 2 := (Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)
  have gy : g ∣ y := Nat.gcd_dvd_left _ _
  have hb : g ∣ 2*d7 x + y*b7 x :=
    dvd_add (dvd_mul_of_dvd_left hg _) (dvd_mul_of_dvd_left gy _)
  have hl : g*y ∣ e*form7 x y := by
    have hc : g ∣ (x+3)*(x+6) := by
      rw [show (x+3)*(x+6) = (x+3)*((x+3)+1) + 2*(x+3) by ring]
      exact dvd_add (consecutive7 hg) (dvd_mul_of_dvd_left hg _)
    rw [form7,mul_add,←mul_assoc,mul_comm (e*x^7),mul_comm y]
    exact dvd_add (mul_dvd_mul hc h0)
      (dvd_mul_of_dvd_right (mul_dvd_mul hb (dvd_refl _)) e)
  have hr : g*(y+2) ∣ e*form7 x y := by
    have hc : g ∣ x*(x+1)+4 := dvd_add (consecutive7 hg) (hg.trans (by decide : 2 ∣ 4))
    have ht : g*(y+2) ∣ (2*(3*x))*(e*(x+2)^7) + e*((2*b7 x)*(y+2)) :=
      dvd_add (mul_dvd_mul (dvd_mul_of_dvd_left hg _) h2)
        (dvd_mul_of_dvd_right (mul_dvd_mul (dvd_mul_of_dvd_left hg _) (dvd_refl _)) _)
    apply (Nat.dvd_add_left ht).mp
    rw [show e*form7 x y + ((2*(3*x))*(e*(x+2)^7) + e*((2*b7 x)*(y+2))) =
      (x*(x+1)+4)*(e*(x+2)^7) + e*((2*d7 x + y*b7 x)*(y+2)) by unfold form7 d7 b7; ring]
    exact dvd_add (mul_dvd_mul hc h2)
      (dvd_mul_of_dvd_right (mul_dvd_mul hb (dvd_refl _)) _)
  have hgF : g ∣ e*form7 x y := (dvd_mul_right _ y).trans hl
  have hm := Nat.lcm_dvd ((Nat.dvd_div_iff_mul_dvd hgF).mpr hl)
    ((Nat.dvd_div_iff_mul_dvd hgF).mpr hr)
  rw [←Nat.gcd_mul_lcm]
  exact (Nat.dvd_div_iff_mul_dvd hgF).mp hm

/-- Both endpoint congruences absorb their common gcd. This holds even
    when x and y have different parity. -/
theorem formDvd7 {x y e : ℕ} (hd : ∀ i : ℕ, i ≤ 2 → y+i ∣ e*(x+i)^7) :
    y*(y+1)*(y+2) ∣ e*form7 x y := by
  have hp := endpoints7 (hd 0 (by decide)) (hd 2 (by decide))
  have hm : y+1 ∣ e*form7 x y := by
    have ht : y+1 ∣ 18*(e*(x+1)^7) + (y+1)*(e*b7 x) :=
      dvd_add (dvd_mul_of_dvd_right (hd 1 (by decide)) _) (dvd_mul_right _ _)
    apply (Nat.dvd_add_left ht).mp
    rw [show e*form7 x y + (18*(e*(x+1)^7) + (y+1)*(e*b7 x)) =
      (x+1)^2*(e*(x+1)^7) + (y+1)*(e*(2*d7 x + y*b7 x)) by unfold form7 d7 b7; ring]
    exact dvd_add (dvd_mul_of_dvd_right (hd 1 (by decide)) _) (dvd_mul_right _ _)
  have hc : (y*(y+2)).Coprime (y+1) :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right y)).mul_left
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (y+1))).symm
  rw [mul_right_comm]
  exact hc.mul_dvd_of_dvd_of_dvd hp hm

private theorem formUpper7 (x y : ℕ) :
    form7 x y ≤ ((x+1)^3)^3 + 42*((x+1)^3)^2*(y+1) +
      (210*(x+1)^3+63*(x+1))*(y+1)^2 := by
  unfold form7 d7 b7
  ring_nf
  omega

private theorem scalar7 {M X Y K e : ℕ} (hm : 0 < M) (hy : 0 < Y) (he : 0 < e)
    (hk : 200 ≤ K) (hc : 4*(210*M+63*X)+M ≤ 4*K*M)
    (hf : Y^3 ≤ e*(M^3 + 42*M^2*Y + (210*M+63*X)*Y^2)+Y) :
    Y < K*M*e := by
  by_contra! h
  have h1 : 200*M ≤ Y := (Nat.mul_le_mul_right M hk).trans
    ((Nat.le_mul_of_pos_right _ he).trans h)
  have h2 : M ≤ Y := (Nat.le_mul_of_pos_left M (by decide : 0<200)).trans h1
  have h3 : Y ≤ e*M^2*Y := Nat.le_mul_of_pos_left _ (by positivity)
  have h4 : 0 < e*M^2*Y := by positivity
  linarith only [hf,h3,h4,Nat.mul_le_mul_left (e*M^2) h2,Nat.mul_le_mul_left (e*M*Y) h1,
    Nat.mul_le_mul_right (e*Y^2) hc,Nat.mul_le_mul_right (Y^2) h]

private theorem bound7 {x y e K : ℕ} (hx : 0 < x) (he : 0 < e)
    (hd : ∀ i : ℕ, i ≤ 2 → y+i ∣ e*(x+i)^7) (hk : 200 ≤ K)
    (hc : 4*(210*(x+1)^3+63*(x+1))+(x+1)^3 ≤ 4*K*(x+1)^3) :
    y+1 < K*(x+1)^3*e := by
  have hp : 0 < form7 x y := by unfold form7; positivity
  have hl := (Nat.le_of_dvd (Nat.mul_pos he hp) (formDvd7 hd)).trans
    (Nat.mul_le_mul_left e (formUpper7 x y))
  apply scalar7 (by positivity) (by positivity) he hk hc
  rw [show (y+1)^3 = y*(y+1)*(y+2)+(y+1) by ring]
  exact Nat.add_le_add_right hl _

/-- Sevenfold exponent cap at all three positions. Once the polynomial
    gives 212, the integer quotient e*x^7/y removes the small borderline
    cases and reduces the constant to 211. -/
theorem seven91 {x y e : ℕ} (hx : 0 < x) (hxy : x < y) (he : 0 < e)
    (hd : ∀ i : ℕ, i ≤ 2 → y+i ∣ e*(x+i)^7) :
    y+1 < 211*(x+1)^3*e := by
  have hd0 : y ∣ e*x^7 := hd 0 (by decide)
  by_cases hs : x ≤ 4
  · have hy := Nat.le_of_dvd (by positivity : 0 < e*x^7) hd0
    rcases (show x=1 ∨ x=2 ∨ x=3 ∨ x=4 by omega) with rfl|rfl|rfl|rfl <;>
      norm_num at hy ⊢ <;> omega
  by_cases hl : 9 ≤ x
  · apply bound7 hx he hd (by decide)
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hl
    ring_nf
    omega
  have hu : y+1 < 212*(x+1)^3*e := by
    apply bound7 hx he hd (by decide)
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ x by omega)
    ring_nf
    omega
  by_contra! h
  obtain ⟨k,hk⟩ := hd0
  have hk' : 0 < k := Nat.pos_of_mul_pos_left (show 0 < y*k by rw [←hk]; positivity)
  have hy : 0 < y := hx.trans hxy
  have low : (211*(x+1)^3-1)*e ≤ y := by rw [Nat.sub_mul,one_mul]; omega
  have h1 : (211*(x+1)^3-1)*k ≤ x^7 := by
    apply Nat.le_of_mul_le_mul_left _ he
    rw [hk,mul_left_comm]
    simpa only [mul_assoc] using Nat.mul_le_mul_right k low
  have h2 : x^7 < 212*(x+1)^3*k := by
    apply Nat.lt_of_mul_lt_mul_left (a := e)
    rw [hk,mul_left_comm]
    simpa only [mul_assoc] using Nat.mul_lt_mul_of_pos_right ((Nat.lt_succ_self _).trans hu) hk'
  rcases (show x=5 ∨ x=6 ∨ x=7 ∨ x=8 by omega) with rfl|rfl|rfl|rfl <;>
    norm_num at h1 h2 <;> omega

end Stage91
#print axioms Stage91.formDvd7
#print axioms Stage91.seven91
