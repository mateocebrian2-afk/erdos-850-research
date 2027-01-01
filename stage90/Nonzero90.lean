import GrowthForm90

namespace Stage90
namespace Nonzero

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- Terms with at least three powers of y, after dividing by y^3. -/
private def tail (x y : ℤ) : ℤ :=
  437580*x^10 - 364650*x^9*y + 2285140*x^8 - 2187900*x^7*y + 1392300*x^6*y^2 + 742560*x^6 - 1361360*x^5*y - 464100*x^4*y^2 + 1113840*x^4 + 994500*x^3*y^3 - 1219920*x^3*y - 2065500*x^2*y^4 + 3573400*x^2*y^2 - 1454112*x^2 + 1893375*x*y^5 - 3610800*x*y^3 + 1709520*x*y - 592500*y^4 + 1163280*y^2 - 570240

private theorem tailDvd {x y m n : ℤ} (hy : y ≠ 0) (he : x^5*n = y*m)
    (hz : growthForm90 x y = 0) : m ∣ n^3 * tail x y := by
  let a := 1020 - 13*x^2
  let b := -6460*x^4 + 18564*x^2 + 291720
  let c := 14280*x^8 - 216580*x^6 - 1166880*x^4 - 350064*x^2
  have eq : y^3 * (m^3*a + m^2*n*b + m*n^2*c + n^3*tail x y) = 0 := by
    calc
      _ = (y*m)^3*a + (y*m)^2*n*y*b + (y*m)*n^2*y^2*c + y^3*n^3*tail x y := by ring
      _ = growthForm90 x y * n^3 := by
        rw [← he]
        unfold growthForm90 tail a b c
        ring
      _ = 0 := by rw [hz,zero_mul]
  have h := (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ hy)
  refine ⟨-(m^2*a + m*n*b + n^2*c), ?_⟩
  linarith only [h]

private theorem tailCommon (p x y : ℤ) :
    p^2 ∣ tail (p*x) (p*y) + 570240 := by
  refine ⟨437580*p^8*x^10 - 364650*p^8*x^9*y + 2285140*p^6*x^8 - 2187900*p^6*x^7*y + 1392300*p^6*x^6*y^2 + 742560*p^4*x^6 - 1361360*p^4*x^5*y - 464100*p^4*x^4*y^2 + 994500*p^4*x^3*y^3 - 2065500*p^4*x^2*y^4 + 1893375*p^4*x*y^5 + 1113840*p^2*x^4 - 1219920*p^2*x^3*y + 3573400*p^2*x^2*y^2 - 3610800*p^2*x*y^3 - 592500*p^2*y^4 - 1454112*x^2 + 1709520*x*y + 1163280*y^2, ?_⟩
  unfold tail
  ring

private theorem tailTwo (x y : ℤ) : ¬ (256 : ℤ) ∣ tail (8*x) (2*y) := by
  rintro ⟨k, hk⟩
  unfold tail at hk
  rcases Int.even_or_odd y with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> ring_nf at hk <;> omega

private theorem tailThree (x y : ℤ) : ¬ (243 : ℤ) ∣ tail (9*x) (3*y) := by
  rintro ⟨k, hk⟩
  unfold tail at hk
  have hr : y = 3*(y/3) ∨ y = 3*(y/3)+1 ∨ y = 3*(y/3)+2 := by omega
  rcases hr with h | h | h <;> rw [h] at hk <;> ring_nf at hk <;> omega


private theorem supports {X Y m p : ℕ} (he : m ∣ X^5)
    (hs : ∀ q : ℕ, Nat.Prime q → (q ∣ X ↔ q ∣ Y))
    (hp : Nat.Prime p) (hd : p ∣ m) : p ∣ X ∧ p ∣ Y := by
  have hx := hp.dvd_of_dvd_pow (hd.trans he)
  exact ⟨hx, (hs p hp).mp hx⟩

private theorem highPower {X m p k : ℕ} (hx : 0 < X) (he : m ∣ X^5)
    (hp : Nat.Prime p) (h : p^(5*k+1) ∣ m) : p^(k+1) ∣ X := by
  have hv : p^(5*k+1) ∣ X^5 := h.trans he
  have hv' := (hp.pow_dvd_iff_le_factorization (by positivity : X^5 ≠ 0)).mp hv
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hv'
  exact (hp.pow_dvd_iff_le_factorization hx.ne').mpr (by omega)

private theorem constantDvd {X Y m p : ℕ} (he : m ∣ X^5)
    (hs : ∀ q : ℕ, Nat.Prime q → (q ∣ X ↔ q ∣ Y))
    (ht : (m:ℤ) ∣ tail X Y) (hp : Nat.Prime p) (hd : p ∣ m) :
    p ∣ 570240 ∧ (p^2 ∣ m → p^2 ∣ 570240) := by
  obtain ⟨hx,hy⟩ := supports he hs hp hd
  have hc : ((p^2:ℕ):ℤ) ∣ tail X Y + 570240 := by
    obtain ⟨x, hx⟩ := hx
    obtain ⟨y, hy⟩ := hy
    rw [hx, hy, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul]
    exact tailCommon p x y
  have help : ∀ r : ℕ, r ∣ p^2 → r ∣ m → r ∣ 570240 := by
    intro r hr hr'
    have h₁ := (Int.natCast_dvd_natCast.mpr hr).trans hc
    have h₂ := (Int.natCast_dvd_natCast.mpr hr').trans ht
    have h₃ := dvd_sub h₁ h₂
    rw [add_sub_cancel_left] at h₃
    exact Int.natCast_dvd_natCast.mp h₃
  exact ⟨help p (by rw [sq]; exact dvd_mul_right _ _) hd, help (p^2) (dvd_refl _)⟩

private theorem classify {p : ℕ} (hp : Nat.Prime p) (h : p ∣ 570240) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 11 := by
  rw [show 570240 = 2^7 * 3^4 * 5 * 11 by decide] at h
  simp only [hp.dvd_mul] at h
  rcases h with ((h|h)|h)|h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h)))
  · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h)))
  · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).mp h)))

private theorem smallTwo {X Y m : ℕ} (hx : 0 < X) (he : m ∣ X^5)
    (hs : ∀ q : ℕ, Nat.Prime q → (q ∣ X ↔ q ∣ Y))
    (ht : (m:ℤ) ∣ tail X Y) : ¬ 2^11 ∣ m := by
  intro h
  have h' := highPower (k:=2) hx he Nat.prime_two h
  obtain ⟨x,hx'⟩ := h'
  have hy := (supports he hs Nat.prime_two ((show 2 ∣ 2^11 by decide).trans h)).2
  obtain ⟨y,hy'⟩ := hy
  have H := (Int.natCast_dvd_natCast.mpr ((show 256 ∣ 2^11 by decide).trans h)).trans ht
  rw [hx', hy', Nat.cast_mul, Nat.cast_mul] at H
  exact tailTwo x y H

private theorem smallThree {X Y m : ℕ} (hx : 0 < X) (he : m ∣ X^5)
    (hs : ∀ q : ℕ, Nat.Prime q → (q ∣ X ↔ q ∣ Y))
    (ht : (m:ℤ) ∣ tail X Y) : ¬ 3^6 ∣ m := by
  intro h
  have h' := highPower (k:=1) hx he Nat.prime_three h
  obtain ⟨x,hx'⟩ := h'
  have hy := (supports he hs Nat.prime_three ((show 3 ∣ 3^6 by decide).trans h)).2
  obtain ⟨y,hy'⟩ := hy
  have H := (Int.natCast_dvd_natCast.mpr ((show 243 ∣ 3^6 by decide).trans h)).trans ht
  rw [hx', hy', Nat.cast_mul, Nat.cast_mul] at H
  exact tailThree x y H


private theorem valBound {m p k : ℕ} (hm : 0 < m) (hp : Nat.Prime p)
    (hu : ¬ p^(k+1) ∣ m) (hl : p^k ∣ 13685760) :
    m.factorization p ≤ Nat.factorization 13685760 p := by
  have H := (hp.pow_dvd_iff_le_factorization (by decide : 13685760 ≠ 0)).mp hl
  rw [hp.pow_dvd_iff_le_factorization hm.ne'] at hu
  omega

/-- The numerator of X^5/Y in lowest terms is bounded at a zero. -/
theorem quotientDvd {X Y m n : ℕ} (hx : 0 < X) (hy : 0 < Y) (hm : 0 < m)
    (he : m ∣ X^5) (hc : Nat.Coprime m n) (hr : X^5*n = Y*m)
    (hs : ∀ p : ℕ, Nat.Prime p → (p ∣ X ↔ p ∣ Y))
    (hz : growthForm90 (X:ℤ) (Y:ℤ) = 0) : m ∣ 13685760 := by
  have hd := tailDvd (show (Y:ℤ) ≠ 0 by positivity)
    (show (X:ℤ)^5*n = (Y:ℤ)*m by exact_mod_cast hr) hz
  have ht : (m:ℤ) ∣ tail X Y := by
    rw [Int.natCast_dvd] at hd ⊢
    rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hd
    exact (hc.pow_right 3).dvd_of_dvd_mul_left hd
  apply (Nat.factorization_le_iff_dvd hm.ne' (by decide : 13685760 ≠ 0)).mp
  intro p
  by_cases hp : Nat.Prime p
  · by_cases hd : p ∣ m
    · obtain ⟨hc, hc'⟩ := constantDvd he hs ht hp hd
      rcases classify hp hc with rfl | rfl | rfl | rfl
      · exact valBound (k:=10) hm hp (smallTwo hx he hs ht) (by decide)
      · exact valBound (k:=5) hm hp (smallThree hx he hs ht) (by decide)
      · exact valBound (k:=1) hm hp (fun h => (by decide : ¬ 5^2 ∣ 570240) (hc' h)) (by decide)
      · exact valBound (k:=1) hm hp (fun h => (by decide : ¬ 11^2 ∣ 570240) (hc' h)) (by decide)
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end Nonzero

/-- Nonvanishing uses only support equality for the middle entries. -/
theorem nonzero90 {X Y : ℕ} (hX : 240 ≤ X) (hY : 0 < Y)
    (hYX : Y ≤ X^2) (hs : ∀ p : ℕ, Nat.Prime p → (p ∣ X ↔ p ∣ Y)) :
    growthForm90 (X:ℤ) (Y:ℤ) ≠ 0 := by
  intro hz
  have hx : 0 < X := by omega
  obtain ⟨m,n,hc,he,hf⟩ := Nat.exists_coprime (X^5) Y
  have hm : 0<m := by
    by_contra! h
    have hzero := he.trans (by rw [show m=0 by omega, zero_mul] : m * Nat.gcd (X^5) Y=0)
    exact (by positivity : 0<X^5).ne' hzero
  have hr : X^5*n=Y*m := by
    calc
      _ = m * Nat.gcd (X^5) Y * n := congrArg (· * n) he
      _ = n * Nat.gcd (X^5) Y * m := by ring
      _ = _ := congrArg (· * m) hf.symm
  have hd := Nonzero.quotientDvd hx hY hm (Dvd.intro _ he.symm) hc hr hs hz
  have hu := Nat.le_of_dvd (by decide : 0 < 13685760) hd
  have hl : X^3 ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < X^2 by positivity)
    calc
      X^2 * X^3 = X^5 := by ring
      _ = m * Nat.gcd (X^5) Y := he
      _ ≤ m * X^2 := Nat.mul_le_mul_left m ((Nat.gcd_le_right (X^5) hY).trans hYX)
      _ = X^2 * m := mul_comm _ _
  have h := (Nat.pow_le_pow_left hX 3).trans (hl.trans hu)
  exact (by decide : ¬ (240:ℕ)^3 ≤ 13685760) h

end Stage90

#print axioms Stage90.nonzero90
