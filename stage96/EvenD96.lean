import RiseMultiplier96

/-! A bound on the denominator product when all drops are 2-adic. -/
namespace Stage96
open Stage95
set_option maxHeartbeats 1500000

private theorem slotEq (a b : ℕ) :
    part95 a b 1 * Nat.gcd a b = a := by
  unfold part95
  rw [pow_one]
  exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

private theorem allTwo {x y : ℕ}
    (hd : ∀ p : ℕ, p.Prime → p ∣ tail95 x y 1 → p=2)
    {i : ℕ} (hi : i≤2) (ha : part95 (x+i) (y+i) 1 ≠ 1) :
    2 ∣ part95 (x+i) (y+i) 1 := by
  obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd ha
  have ht : p ∣ tail95 x y 1 := by
    unfold tail95
    rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
    exact dvd_mul_of_dvd_right h _
  exact (hd p hp ht) ▸ h

private theorem halves {a b : ℕ} (ha : 0<a) (he : 2 ∣ a) (hf : 2 ∣ b) :
    2*part95 a b 1 ≤ a ∧ (2 ∣ part95 a b 1 → 4 ∣ a) := by
  have hh := Nat.dvd_gcd he hf
  have ht := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ ha) hh
  constructor
  · rw [mul_comm]
    exact (Nat.mul_le_mul_left _ ht).trans_eq (slotEq a b)
  · intro hd
    exact (show 2*2 ∣ part95 a b 1 * Nat.gcd a b from mul_dvd_mul hd hh).trans
      (dvd_of_eq (slotEq a b))

/-- When all reduced denominators are powers of two at even endpoints,
    2D cannot reach x+2. The endpoint would need another factor of two
    in the reduced numerator, contradicting coprimality. -/
theorem evenD96 {x y : ℕ} (hx : 0<x) (hxy : x<y) (hr : upperRad95 y ∣ y-x)
    (he : 2∣x) (hd : ∀ p : ℕ, p.Prime → p∣tail95 x y 1 → p=2) :
    2*tail95 x y 1 ≤ x+1 := by
  have hy : 2 ∣ y := by
    by_contra ho
    have hev : 2 ∣ y+1 := by omega
    have hh : 2 ∣ block95 y := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hev _) _
    have ht : 2 ∈ (block95 y).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hh,
        by have := hx.trans hxy; unfold block95; positivity⟩
    have hg := (show 2 ∣ upperRad95 y from Finset.dvd_prod_of_mem id ht).trans hr
    omega
  have h0 : part95 x y 1 ≠ 1 → 2 ∣ part95 x y 1 := allTwo hd (i:=0) (by decide)
  have h2 := allTwo hd (i:=2) (by decide)
  have h1 : part95 (x+1) (y+1) 1 = 1 := by
    by_contra h
    have hh := allTwo hd (i:=1) (by decide) h
    have ht : 2 ∣ x+1 := hh.trans ⟨_,(slotEq (x+1) (y+1)).symm⟩
    omega
  have hleft := halves hx he hy
  have hright := halves (by omega : 0<x+2) (by omega) (by omega : 2 ∣ y+2)
  rw [tail95,h1,mul_one]
  by_cases hd2 : part95 (x+2) (y+2) 1 = 1
  · rw [hd2,mul_one]
    exact hleft.1.trans (by omega)
  have hh2 := h2 hd2
  have hd0 : part95 x y 1 = 1 := by
    by_contra h
    have hh := hleft.2 (h0 h)
    have ht := hright.2 hh2
    omega
  rw [hd0,one_mul]
  by_contra! h
  have heq : 2*part95 (x+2) (y+2) 1 = x+2 := by have := hright.1; omega
  have hg : Nat.gcd (x+2) (y+2) = 2 := by
    apply Nat.mul_left_cancel (partPos95 (by omega : 0<x+2) (y+2) 1)
    rw [slotEq,mul_comm _ 2,heq]
  obtain ⟨q,hq,hq',hqx⟩ := risePrime96 hx hxy hr (i:=2) (j:=1) (by decide) (by decide)
  have hn : q ∣ part95 (y+2) (x+2) 1 := hq'.trans (Nat.gcd_dvd_left _ _)
  have hqy : q ∣ y+2 := hn.trans ⟨_,(slotEq (y+2) (x+2)).symm⟩
  have ht := Nat.dvd_gcd hqx hqy
  rw [hg] at ht
  have hqeq : q=2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ht
  subst q
  have hcop : (part95 (x+2) (y+2) 1).Coprime (part95 (y+2) (x+2) 1) := by
    unfold part95
    rw [pow_one,pow_one,Nat.gcd_comm (y+2)]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (by omega))
  exact (by decide : 2 ≠ 1) (Nat.eq_one_of_dvd_coprimes hcop hh2 hn)

end Stage96
