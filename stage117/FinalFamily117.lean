import CrtFamily117
import LocalFamily117
import ProgressFamily117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096


/-- Both one-prime projections with the 97-component lift to every
precision, whereas the two-prime test already fails at the first power. -/
theorem mainFamily117 {a b d v r u : ℕ}
    (ed : d=1+stepFamily117*(2+3*b))
    (ev : v=d+5*stepFamily117*(2+3*a))
    (er : r=6710887*d+3*stepFamily117*(2+3*a))
    (eu : u=v+2^24*d) (hd : d.Prime) (hv : v.Prime) (hr : r.Prime) :
    u.Coprime v ∧ 3*97∣u ∧ d ≡ u [MOD 8] ∧ 2*u+v=5*r ∧ (pool114 u v).Coprime 6533 ∧
    (∀ p : ℕ, p=47 ∨ p=139 → ∃ z : ℕ, v∣z ∧ 5∣z ∧ 2∣z+1 ∧ r∣z+2 ∧
      ∀ n B : ℕ, ∃ i j k : ℕ, B ≤ i ∧ B ≤ j ∧ B ≤ k ∧
        5^i ≡ target114 z u v 0 [MOD (97*p)^n] ∧
        2^j ≡ target114 z u v 1 [MOD (97*p)^n] ∧
        r^k ≡ target114 z u v 2 [MOD (97*p)^n]) ∧
    (∀ x : ℕ, ¬shadowFamily117 u v modulusFamily117 x) ∧
    (∀ M x : ℕ, 0<M → pool114 u v∣M → 6533∣M → ¬layer114 u v M x) ∧
    ¬match113 u v := by
  obtain ⟨hc,hu,h8,hE,hco,he,hcov,hno⟩ := progressionFamily117 ed ev er eu hd hv hr
  refine ⟨hc,hu,h8,hE,hco,?_,fun _ => rejectFamily117 hcov.1 hcov.2.1,
    fun _ _ hM hP hm => layerFamily117 hv.pos hM hP hm hcov,hno⟩
  intro p hp
  obtain ⟨t,ht⟩ := projectedFamily117 hcov.1 hcov.2.1 hv hr.pos he hp
  have hm : 97*p∣modulusFamily117 := by rcases hp with rfl|rfl <;> decide
  have hcV : v.Coprime (97*p) := (hcov.2.1.of_dvd hm).gcd_eq.trans (Nat.gcd_one_left _)
  have hcR : r.Coprime (97*p) :=
    (he.of_dvd (hm.trans (dvd_pow_self _ (by decide : 2≠0)))).gcd_eq.trans
      (by rcases hp with rfl|rfl <;> decide)
  have hc5 : Nat.Coprime 5 (97*p) := by rcases hp with rfl|rfl <;> decide
  have hc2 : Nat.Coprime 2 (97*p) := by rcases hp with rfl|rfl <;> decide
  have hlV : 2<v := by
    clear * - a d ev
    unfold stepFamily117 at ev
    omega
  have hlR : 5<r := by
    clear * - a d er
    unfold stepFamily117 at er
    omega
  have h2V : v.Coprime 2 := Nat.coprime_of_lt_prime (by decide) hlV hv
  have h2R : Nat.Coprime 2 r := (Nat.coprime_of_lt_prime (by decide : 2≠0)
    ((by decide : 2<5).trans hlR) hr).symm
  have h5R : Nat.Coprime 5 r := (Nat.coprime_of_lt_prime (by decide) hlR hr).symm
  have hVR : v.Coprime r := (Nat.coprime_primes hv hr).mpr (by
    intro h
    have H := hcov.2.1
    rw [h] at H
    exact (by decide : ¬ 6710887 ≡ 1 [MOD modulusFamily117])
      ((he.of_dvd (dvd_pow_self _ (by decide : 2≠0))).symm.trans H))
  obtain ⟨z,hv0,h5,h2,hr2,hz⟩ := crtFamily117 h2V h2R h5R hVR hr hcV hcR hc5 hc2 t
  exact ⟨z,hv0,h5,h2,hr2,ht z hz⟩

end Stage117
