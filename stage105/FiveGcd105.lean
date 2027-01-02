import All104

/-! The four quadratic factors can absorb at most a single factor of 5
from the cubic excess of an upper term with the same prime support. -/
namespace Stage105
open Stage95 Stage98

theorem fiveGcd105 {a b h : ℕ} (ha : 0<a) (hb : 0<b)
    (hs : ∀ p : ℕ, p.Prime → p∣b → p∣a)
    (hh : h+5=a^2 ∨ h=a^2+5*a+5 ∨ h+5*a=a^2+5 ∨ h+a^2=5) :
    (part95 b a 3).gcd h ∣ 5 := by
  let g := (part95 b a 3).gcd h
  have hg : 0<g := Nat.gcd_pos_of_pos_left h
    (Nat.div_pos (Nat.gcd_le_left _ hb) (Nat.gcd_pos_of_pos_right _ (pow_pos ha 3)))
  have hg' : g∣b := (Nat.gcd_dvd_left _ h).trans
    (show part95 b a 3∣b from ⟨_,(Nat.div_mul_cancel (Nat.gcd_dvd_left b (a^3))).symm⟩)
  have aux {d : ℕ} (hd : d∣g) (hd2 : d∣a^2) (hd5 : d∣5*a) : d∣5 := by
    have hu : d∣h := hd.trans (Nat.gcd_dvd_right _ _)
    rcases hh with he|he|he|he
    · rw [←he] at hd2
      exact (Nat.dvd_add_right hu).mp hd2
    · rw [he] at hu
      exact (Nat.dvd_add_right (dvd_add hd2 hd5)).mp hu
    · have h' := dvd_add hu hd5
      rw [he] at h'
      exact (Nat.dvd_add_right hd2).mp h'
    · rw [←he]
      exact dvd_add hu hd2
  change g∣5
  rcases eq_or_lt_of_le (show 1≤g by omega) with he|he
  · rw [←he]; exact one_dvd _
  have hp5 : Nat.Prime 5 := by decide
  obtain ⟨k,hk,hg5⟩ := pureSupport98 (p:=5) he (by
    intro p hp hd
    have hd' := hs p hp (hd.trans hg')
    exact (Nat.prime_dvd_prime_iff_eq hp hp5).mp (aux hd
      (hd'.trans (dvd_pow_self _ (by decide))) (dvd_mul_of_dvd_right hd' _)))
  have h5 : 5∣g := by rw [hg5]; exact dvd_pow_self _ hk.ne'
  have ha5 := hs 5 hp5 (h5.trans hg')
  have hk1 : k=1 := by
    by_contra hne
    have h25 : 5^2∣g := by rw [hg5]; exact pow_dvd_pow _ (by omega)
    have h25' := aux h25 (pow_dvd_pow_of_dvd ha5 2)
      (by rw [pow_two]; exact mul_dvd_mul (dvd_refl _) ha5)
    exact (by decide : ¬5^2∣5) h25'
  rw [hg5,hk1,pow_one]

end Stage105
