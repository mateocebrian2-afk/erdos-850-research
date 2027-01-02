import ContrastMix114
import Mathlib.Tactic.NormNum.Prime

/-! All individual prime powers of the normalized numerator can pass
on the same allocation of the endpoint supports. -/
namespace Stage114
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113

set_option maxHeartbeats 800000

def fitsMix114 (s : ℕ) :=
  ∃ i j k l : ℕ, 0 < i ∧ 0<j ∧ 0<k ∧ 0<l ∧
    7^i*17^j ≡ 1 [MOD s] ∧ 7^i*17^j ≡ 3 [MOD 4] ∧
    179^k*31^l ≡ 1 [MOD s] ∧ 179^k*31^l ≡ 3 [MOD 4]

private theorem lowerMix114 {s m : ℕ} (h : fitsMix114 m) (hs : s∣m) : fitsMix114 s := by
  obtain ⟨i,j,k,l,hi,hj,hk,hl,h0,h1,h2,h3⟩ := h
  exact ⟨i,j,k,l,hi,hj,hk,hl,h0.of_dvd hs,h1,h2.of_dvd hs,h3⟩

theorem singleMix114 (p a : ℕ) (hp : p.Prime) (ha : p^a∣330165) : fitsMix114 (p^a) := by
  have h9 : fitsMix114 9 := by refine ⟨3,2,2,3,?_⟩;decide
  by_cases h : a=0
  · rw [h,pow_zero];exact lowerMix114 h9 (one_dvd _)
  have hpd : p∣9*5*11*23*29 := (dvd_pow_self p h).trans ha
  have step {q : ℕ} (he : p=q) (h2 : ¬q^2∣330165) (hf : fitsMix114 q) :
      fitsMix114 (p^a) := by
    subst p
    have hlt : a<2 := lt_of_not_ge (fun h => h2 ((pow_dvd_pow _ h).trans ha))
    rwa [show a=1 by omega,pow_one]
  rw [hp.dvd_mul,hp.dvd_mul,hp.dvd_mul,hp.dvd_mul] at hpd
  rcases hpd with (((hp3|hp5)|hp11)|hp23)|hp29
  · have hp' : p=3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      (hp.dvd_of_dvd_pow (show p ∣ 3^2 from hp3))
    subst p
    have hlt : a<3 := lt_of_not_ge (fun h => (show ¬3^3∣330165 by decide) ((pow_dvd_pow _ h).trans ha))
    exact lowerMix114 h9 (pow_dvd_pow 3 (show a≤2 by omega))
  · apply step ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hp5) (by decide)
    refine ⟨1,3,2,1,?_⟩;decide
  · apply step ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).mp hp11) (by decide)
    refine ⟨3,1,1,2,?_⟩;decide
  · apply step ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23)).mp hp23) (by decide)
    refine ⟨7,3,4,3,?_⟩;decide
  apply step ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 29)).mp hp29) (by decide)
  refine ⟨7,4,1,6,?_⟩;decide

theorem concreteMix114 : ¬ fitsMix114 15 ∧ ¬ match113 330165 1 := by
  constructor
  · rintro ⟨i,j,_,_,_,_,_,_,h15,h4,_⟩
    obtain ⟨l,hl,hh,hbad⟩ := transferMix114 (show 0<7^i*17^j by positivity)
      (by decide : 0<1) h15 (fun h => (show ¬ 3 ≡ 1 [MOD 4] by decide) (h4.symm.trans h))
    rw [mul_one] at hh
    rcases hl.dvd_mul.mp hh with h|h
    · have h7 := (Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 7)).mp (hl.dvd_of_dvd_pow h)
      subst l
      exact hbad (by decide)
    have h17 := (Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 17)).mp (hl.dvd_of_dvd_pow h)
    subst l
    exact hbad (by decide)
  have hm : Squarefree (59*1399 : ℕ) :=
    (Nat.squarefree_mul (by decide : Nat.Coprime 59 1399)).mpr
      ⟨(show Nat.Prime 59 by decide).squarefree,(show Nat.Prime 1399 by norm_num).squarefree⟩
  apply excludeMix114 (u:=330165) (v:=1) (r:=31) (m:=59*1399)
    (by decide) (by decide) (Nat.coprime_one_right _) (by decide) (by decide) (by decide) hm
  intro l hl hh
  change l∣7*17*179*31 at hh
  rw [hl.dvd_mul,hl.dvd_mul,hl.dvd_mul] at hh
  rcases hh with ((h|h)|h)|h
  · have he := (Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 7)).mp h
    subst l;right;decide
  · have he := (Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 17)).mp h
    subst l;right;decide
  · have he := (Nat.prime_dvd_prime_iff_eq hl (by norm_num : Nat.Prime 179)).mp h
    subst l;right;decide
  exact Or.inl ((Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 31)).mp h)

end Stage114
