import Join91
import Last91
import TightCRT91

namespace Stage91
open Stage90
set_option maxHeartbeats 1500000

theorem rejectPairs91 : Reject91 := by
  intro a b c z d hz hm ha hb hc hab hd H
  rcases H with ⟨hl,hr⟩|⟨hl,hr⟩
  · exact tightCRT91 hz hm ha hb hc hab hd hl hr
  · exact tightRev91 hz hm ha hb hc hab hd hl hr

/-- At or above the square one multiplicity reaches at least 21/4.
    Strict inequality in the conclusion is not asserted. -/
theorem quarter91 {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p ∣ x+i ∧
      21*(x+i).factorization p ≤ 4*(y+i).factorization p := by
  by_contra hn
  have H (i : ℕ) (hi : i≤2) (p : ℕ) (hp : p.Prime) (hd : p∣y+i) :
      4*(y+i).factorization p < 21*(x+i).factorization p :=
    lt_of_not_ge (fun he => hn ⟨i,p,hi,hp,(hs i hi p hp).mpr hd,he⟩)
  obtain ⟨i,hi,hu,hd,h⟩ := singleSpot91 rejectPairs91 hx hxy hY hs H
  rcases h with he|he
  · rw [he] at hd
    have d : 3^26 ∣ y+i := by
      have h3 := radSupport91 (by decide : 0 < 3) Nat.prime_three (dvd_refl _)
      exact ((mul_dvd_mul (dvd_refl (3^21)) (pow_dvd_pow_of_dvd h3 5)).trans hd : 3^21*3^5 ∣ y+i)
    have hy : 0 < y := by omega
    obtain ⟨_,hv⟩ := common91 (x:=x) hy
    rw [he] at hv
    have ho := even91 hx hY rfl hv ((hs 0 (by decide) 2 Nat.prime_two).mpr)
    exact nine91 hy hi (hv i hi) d ho
  · rw [he] at hd hu
    have h2 := radSupport91 (by decide : 0 < 4) Nat.prime_two (by decide)
    have d : 2^47 ∣ y+i :=
      ((mul_dvd_mul (dvd_refl (4^21)) (pow_dvd_pow_of_dvd h2 5)).trans hd : 4^21*2^5 ∣ y+i)
    exact last91 hx hxy hY hs he ⟨i,hi,hu,d⟩

end Stage91
#print axioms Stage91.quarter91
