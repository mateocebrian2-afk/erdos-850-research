import Main114
import Mathlib.NumberTheory.Multiplicity

/-! Simultaneous lifting over arbitrary odd moduli. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 1300000

theorem lteOrder115 {A B m : ℕ} (hm : Odd m) (hBA : B<A) (hco : A.Coprime m)
    (h : ∀ p : ℕ, p.Prime → p∣m → A ≡ B [MOD p]) (f : ℕ) :
    A^f ≡ B^f [MOD m] ↔ m∣f*(A-B) := by
  by_cases hf : f=0
  · rw [hf,zero_mul]
    exact iff_of_true Nat.ModEq.rfl (dvd_zero _)
  have he : ∀ p k : ℕ, p.Prime → p^k∣m →
      (p^k∣A^f-B^f ↔ p^k∣f*(A-B)) := by
    intro p k hp hpk
    by_cases hk : k=0
    · simp [hk]
    have hpm := (dvd_pow_self p hk).trans hpk
    have hu : ¬p∣A := fun hd => hp.not_dvd_one
      (hco.gcd_eq_one ▸ Nat.dvd_gcd hd hpm)
    have hodd : p≠2 := by rintro rfl;exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hpm)
    have ha := (Nat.modEq_iff_dvd' hBA.le).mp (h p hp hpm).symm
    letI : Fact p.Prime := ⟨hp⟩
    rw [hp.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left hBA hf)),
      hp.pow_dvd_iff_le_factorization (mul_ne_zero hf (Nat.sub_ne_zero_of_lt hBA)),
      Nat.factorization_mul hf (Nat.sub_ne_zero_of_lt hBA),Finsupp.add_apply,
      Nat.factorization_def _ hp,Nat.factorization_def _ hp,Nat.factorization_def _ hp,
      padicValNat.pow_sub_pow (hp.odd_of_ne_two hodd) hBA ha hu hf,add_comm]
  rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' (Nat.pow_lt_pow_left hBA hf).le,
    Nat.dvd_iff_prime_pow_dvd_dvd,Nat.dvd_iff_prime_pow_dvd_dvd (f*(A-B)) m]
  exact ⟨fun h p k hp hk => (he p k hp hk).mp (h p k hp hk),
    fun h p k hp hk => (he p k hp hk).mpr (h p k hp hk)⟩

theorem swapOrder115 {m a b : ℕ} (he : a.gcd m=b.gcd m) (f : ℕ) :
    m∣f*a ↔ m∣f*b := by
  have h : gcd m a=gcd m b := by
    change Nat.gcd m a=Nat.gcd m b
    rw [Nat.gcd_comm m a,Nat.gcd_comm m b,he]
  rw [←dvd_mul_gcd_iff_dvd_mul, h, dvd_mul_gcd_iff_dvd_mul]

theorem periodOrder115 {m a : ℕ} (hm : 0<m) (f : ℕ) :
    m∣f*a ↔ m / m.gcd a ∣ f := by
  let g := m.gcd a
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hm
  have hc : (m/g).Coprime (a/g) := Nat.coprime_div_gcd_div_gcd hg
  have hm' : m/g*g=m := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have ha' : a/g*g=a := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  constructor
  · intro h
    apply hc.dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_right hg
    rw [hm',mul_assoc,ha']
    exact h
  rintro ⟨z,hz⟩
  refine ⟨z*(a/g),?_⟩
  change f*a=m*(z*(a/g))
  have hz' : f=m/g*z := hz
  calc
    _ = (m/g*z)*(a/g*g) := by rw [hz',ha']
    _ = (m/g*g)*(z*(a/g)) := by ring
    _ = _ := by rw [hm']

end Stage115
