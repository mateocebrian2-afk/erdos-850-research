import PassPair116
import FailPair116
import Rebuild116

namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

/-- On the enlarged support the only forbidden combination is the
simultaneous presence of both new primes, regardless of precision. -/
theorem mainPair116 {M : ℕ} (hd : pool114 16777217 1∣M)
    (hs : supported114 (pool114 16777217 1*6533) M) :
    (∃ z : ℕ, layer114 16777217 1 M z) ↔ ¬6533∣M := by
  let P := pool114 16777217 1
  refine ⟨fun ⟨_,hl⟩ he => failPair116 hs.1 hd he hl,?_⟩
  intro he
  have hh : ∃ p : ℕ, (p=47 ∨ p=139) ∧ ∀ l : ℕ, l.Prime → l∣M → l∣P*p := by
    have hl (l : ℕ) (hlp : l.Prime) (hlm : l∣M) : l∣P ∨ l=47 ∨ l=139 := by
      have hh := hs.2 l hlp hlm
      change l∣P*(47*139) at hh
      exact (hlp.dvd_mul.mp hh).imp_right (fun h => (hlp.dvd_mul.mp h).imp
        (Nat.prime_dvd_prime_iff_eq hlp (by decide : Nat.Prime 47)).mp
        (Nat.prime_dvd_prime_iff_eq hlp (by decide : Nat.Prime 139)).mp)
    by_cases h : 47∣M
    · refine ⟨47,Or.inl rfl,fun l hlp hlm => ?_⟩
      rcases hl l hlp hlm with h'|rfl|rfl
      · exact dvd_mul_of_dvd_left h' _
      · exact dvd_mul_left _ _
      exact (he ((by decide : Nat.Coprime 47 139).mul_dvd_of_dvd_of_dvd h hlm)).elim
    refine ⟨139,Or.inr rfl,fun l hlp hlm => ?_⟩
    rcases hl l hlp hlm with h'|rfl|rfl
    · exact dvd_mul_of_dvd_left h' _
    · exact (h hlm).elim
    exact dvd_mul_left _ _
  obtain ⟨p,hp,hq⟩ := hh
  have ha : 0<P*p := Nat.mul_pos (by decide) (by omega)
  have ht := cap113 hs.1 ha (Nat.lt_two_pow_self (n:=M)) hq
  rw [mul_pow] at ht
  obtain ⟨z,hz⟩ := passPair116 hp M hs.1
  exact ⟨z,down116 hs.1 hd ht (by rw [←mul_pow];exact pow_pos ha _) (hz M)⟩

end Stage116
