import Heavy96
import EvenD96
import Residue96

namespace Stage96
open Stage95
set_option maxHeartbeats 1300000

theorem evenThreshold96 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (he : 2∣x)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (hu : Heavy96 x y) :
    x+1+scale96 x y ≤ reducedStep96 x y m := by
  have hr : upperRad95 y ∣ y-x := by rw [hm]; exact dvd_mul_left _ _
  have hv := evenD96 hx hxy hr he (heavyDown96 hx hxy hs hu)
  have heq : scale96 x y = 2*tail95 x y 1 := by
    unfold scale96 edge96
    rw [Nat.gcd_eq_right he]
  have hsc : scale96 x y < x+1 := by omega
  have hpos : 0<scale96 x y := by rw [heq]; exact Nat.mul_pos (by decide) (tailPos95 hx _ _)
  have hsq := heavyOdd96 hx hxy hs hu 1 (by decide) (by omega)
  have hdiv := riseOfSquare96 hsq (by decide : 0<2)
  have e := scaleEq96 hx hxy hm
  have hmod : scale96 x y ≡ reducedStep96 x y m [MOD x+1] :=
    (riseCongruences96 hx hxy e).2.of_dvd hdiv
  have hav := (stepAvoid96 hx hxy hr hpos e).2
  rw [if_pos he] at hav
  have hlt : scale96 x y < reducedStep96 x y m := by
    by_contra! h
    have := hmod.eq_of_lt_of_lt hsc (lt_of_le_of_lt h hsc)
    omega
  have hd : x+1 ∣ reducedStep96 x y m - scale96 x y :=
    (Nat.modEq_iff_dvd' hlt.le).mp hmod
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hd
  omega

/-- At every multiplier up to x the odd-prime doubling condition
    forces a denominator prime outside the difference. It suffices to
    bound the reduced multiplier, which may be much smaller than m. -/
theorem reducedMissing96 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hu : Heavy96 x y)
    (ht : reducedStep96 x y m ≤ x) :
    ∃ p : ℕ, Escape96 x y p := by
  have hr : upperRad95 y ∣ y-x := by rw [hm]; exact dvd_mul_left _ _
  by_contra hn
  have hs := matchOfNoEscape96 hxy hr hn
  by_cases he : 2∣x
  · have := evenThreshold96 hx hxy hm he hs hu
    omega
  have h2 : 2≤x := by
    by_contra! h
    have hx1 : x=1 := by omega
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show y≠1 by omega)
    exact hp.not_dvd_one (hx1 ▸ (show p∣x from (hs 0 (by decide) p hp).mpr hd))
  have ho := oddThreshold96 hx hxy hm he hs hu
  nlinarith only [ho,h2,ht]

theorem heavyMissing96 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hu : Heavy96 x y) (ht : m≤x) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬ p∣m*upperRad95 y := by
  rw [←hm]
  exact reducedMissing96 hx hxy hm hu ((Nat.div_le_self _ _).trans ht)

end Stage96
