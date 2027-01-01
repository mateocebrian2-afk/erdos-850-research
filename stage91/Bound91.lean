import Best91
import Height91

namespace Stage91
open Stage90
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048

/-- Eliminate X and E without taking real roots. -/
theorem ceiling91 {x y a b : ℕ} (hx : 0 < x) (hxy : x < y)
    (hY : (x+1)^2 ≤ y+1) (h2 : 2 ∣ y → 2 ∣ x)
    (hb : 0 < b) (ha : 5*b ≤ a) (hc : 17*a ≤ 90*b)
    (H : ∀ i : ℕ, i ≤ 2 → ∀ p : ℕ, p.Prime →
      b*(y+i).factorization p ≤ a*(x+i).factorization p) :
    (y+1)^(90*b-17*a) < 7573500^(2*a) := by
  obtain ⟨he,hd⟩ := common91 (x:=x) (hx.trans hxy)
  have hl := growth91 hx hY he hd h2
  have B : y+1 < 7573500^2 * (excess90 x y)^6 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=y+1)
    calc
      (y+1)*(y+1) = (y+1)^2 := by rw [pow_two]
      _ < (7573500*(x+1)*(excess90 x y)^3)^2 :=
        Nat.pow_lt_pow_left hl (by decide)
      _ = (x+1)^2 * (7573500^2 * (excess90 x y)^6) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hY
  have u := convex91 hx hxy ha H
  have v : (excess90 x y)^a ≤ (y+1)^(3*(a-5*b)) := by
    rw [pow_mul]
    exact u.trans (Nat.pow_le_pow_left (by nlinarith) _)
  have v' : ((excess90 x y)^2)^a*1 ≤ (y+1)^(6*(a-5*b))*1 := by
    rw [←pow_mul, Nat.mul_comm 2 a, pow_mul,
      show 6*(a-5*b)=3*(a-5*b)*2 by omega, pow_mul (y+1)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left v 2)
  have u' : (y+1)^1 < 7573500^2 * ((excess90 x y)^2)^3 := by
    rw [pow_one,←pow_mul (excess90 x y)]
    exact B
  have h := cancel91 (by decide) (by omega) (by omega) u' v'
  rw [one_pow,mul_one,mul_one,←pow_mul,
    show 1*a-3*(6*(a-5*b))=90*b-17*a by omega] at h
  exact h

/-- A discrete improvement over 26/5. A slope in (26/5,177/34]
would have upper multiplicity at least 177, above the ceiling. -/
theorem improved91 {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p ∣ x+i ∧
      177*(x+i).factorization p < 34*(y+i).factorization p := by
  by_contra hn
  have H (i : ℕ) (hi : i≤2) (p : ℕ) (hp : p.Prime) :
      34*(y+i).factorization p ≤ 177*(x+i).factorization p := by
    by_contra! h
    have d := Nat.dvd_of_factorization_pos (show (y+i).factorization p ≠ 0 by omega)
    exact hn ⟨i,p,hi,hp,(hs i hi p hp).mpr d,h⟩
  have hc : (y+1)^51 < 7573500^354 :=
    ceiling91 (a:=177) (b:=34) (by omega) hxy hY ((hs 0 (by decide) 2 Nat.prime_two).mpr)
      (by decide) (by decide) (by decide) H
  obtain ⟨i,p,hi,hp,_,h⟩ := slope91 hx hxy hY hs
  have h' := H i hi p hp
  have hd : p^177 ∣ y+i :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by linarith only [Nat.succ_le_of_lt h, h'])
  have hl := (Nat.pow_le_pow_left hp.two_le 177).trans (Nat.le_of_dvd (by omega) hd)
  have hs' : 2^176 ≤ y+1 := by omega
  have hab := (Nat.pow_le_pow_left hs' 51).trans_lt hc
  exact (by decide +kernel : ¬ ((2:ℕ)^176)^51 < 7573500^354) hab

end Stage91
#print axioms Stage91.improved91
