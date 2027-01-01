import Threshold96

namespace Stage96
open Stage95
set_option maxHeartbeats 1500000

theorem upperVal96 {y p : ℕ} (hy : 0<y) (hp : p.Prime) (hd : p∣block95 y) :
    (upperRad95 y).factorization p = 1 := by
  let s := (block95 y).primeFactors
  have ht : p ∈ s := Nat.mem_primeFactors.mpr ⟨hp,hd,by unfold block95; positivity⟩
  have hn : ¬p ∣ ∏ q ∈ s.erase p, q := by
    intro h
    obtain ⟨q,hq,hf⟩ := (hp.prime.dvd_finset_prod_iff id).mp h
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hq
    exact hne ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hm)).mp hf).symm
  have hz : (∏ q ∈ s.erase p, q) ≠ 0 := fun h => hn (h ▸ dvd_zero p)
  change (∏ q ∈ s, q).factorization p = 1
  rw [←Finset.mul_prod_erase s (fun q => q) ht,Nat.factorization_mul hp.ne_zero hz,
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hn,add_zero,hp.factorization_self]

/-- Express the threshold entirely in terms of y and the proposed multiplier. -/
def UpperCondition96 (y m : ℕ) : Prop :=
  ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p≠2 → p∣y+i →
    2*(m.factorization p+1) ≤ (y+i).factorization p

theorem upperHeavy96 {x y m : ℕ} (hxy : x<y) (hm : y-x=m*upperRad95 y)
    (hu : UpperCondition96 y m) : Heavy96 x y := by
  intro i hi p hp hp2 hd
  have hQ : p∣block95 y := by
    unfold block95
    rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
    exact dvd_mul_of_dvd_right hd _
  have h := Nat.sub_pos_of_lt hxy
  rw [hm] at h
  have h1 := (Nat.pos_of_mul_pos_right h).ne'
  have h2 := (Nat.pos_of_mul_pos_left h).ne'
  rw [hm,Nat.factorization_mul h1 h2,Finsupp.add_apply,upperVal96 (by omega) hp hQ]
  exact hu i hi p hp hp2 hd

theorem cubeThreshold96 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (hu : Heavy96 x y) : (x+1)^3 < y+1 := by
  have hst : scale96 x y < reducedStep96 x y m := by
    by_cases he : 2∣x
    · have := evenThreshold96 hx hxy hm he hs hu
      omega
    have h3 : 3≤x := by
      by_contra! h
      have hx1 : x=1 := by omega
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show y≠1 by omega)
      exact hp.not_dvd_one (hx1 ▸ (show p∣x from (hs 0 (by decide) p hp).mpr hd))
    have ht := oddThreshold96 hx hxy hm he hs hu
    have hv := oddScale96 hx hxy hs hu he
    nlinarith only [ht,hv,h3]
  have hP : 0 < block95 x := by unfold block95; positivity
  have hb := Nat.mul_lt_mul_of_pos_right hst hP
  rw [←scaleEq96 hx hxy hm] at hb
  have hd : block95 x < y-x := Nat.lt_of_mul_lt_mul_left hb
  rw [show (x+1)^3 = block95 x + x + 1 by unfold block95; ring]
  omega

/-- No limit on the valuations at 2 or the number of primes. -/
theorem cubeMissing96 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hu : UpperCondition96 y m)
    (h : y+1 ≤ (x+1)^3 ∨ reducedStep96 x y m ≤ x) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y := by
  rw [←hm]
  have hr : upperRad95 y ∣ y-x := by rw [hm]; exact dvd_mul_left _ _
  have hh := upperHeavy96 hxy hm hu
  rcases h with hl|ht
  · by_contra hn
    exact (not_lt_of_ge hl) (cubeThreshold96 hx hxy hm (matchOfNoEscape96 hxy hr hn) hh)
  exact reducedMissing96 hx hxy hm hh ht

theorem firstMissing96 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=upperRad95 y)
    (hu : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p≠2 → p∣y+i → p^2∣y+i) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣upperRad95 y := by
  have cond : UpperCondition96 y 1 := by
    intro i hi p hp hp2 hd
    simpa using (hp.pow_dvd_iff_le_factorization (by omega : y+i≠0)).mp (hu i hi p hp hp2 hd)
  simpa only [one_mul] using cubeMissing96 hx hxy (m:=1) (by simpa using hm) cond
    (Or.inr (le_trans (Nat.div_le_self _ _) hx))

end Stage96
