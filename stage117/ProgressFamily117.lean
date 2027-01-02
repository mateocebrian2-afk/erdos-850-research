import ShadowFamily117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096


theorem sufficientFamily117 {u v r : ℕ}
    (hu : u ≡ 16777217 [MOD modulusFamily117]) (hv : v ≡ 1 [MOD modulusFamily117])
    (hr : r ≡ 6710887 [MOD modulusFamily117]) (hrp : r.Prime) (he : 2*u+v=5*r)
    (hV : ∀ p : ℕ, p.Prime → p∣v → p ≡ 1 [MOD modulusFamily117])
    (hD : ∀ p : ℕ, p.Prime → p∣u-v+(v-u) → p=2 ∨ p ≡ 1 [MOD modulusFamily117]) :
    coverFamily117 u v := by
  have hh (p : ℕ) (hp : p.Prime) (h : p∣2*u+v) : p=5 ∨ p=r := by
    rw [he] at h
    exact (hp.dvd_mul.mp h).imp (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp
      (Nat.prime_dvd_prime_iff_eq hp hrp).mp
  refine ⟨hu,hv,?_,?_⟩
  · intro p hp h
    rcases h with h|h
    · exact ⟨0,by rw [pow_zero];exact hV p hp h⟩
    rcases hD p hp h with h|h
    · exact ⟨1,by rw [pow_one,h]⟩
    exact ⟨0,by rw [pow_zero];exact h⟩
  intro l hl hle
  rcases hh l hl hle with rfl|rfl
  · refine ⟨6710887,Or.inr rfl,?_⟩
    intro p hp h
    rcases h with h|⟨h,h'⟩
    · exact ⟨0,by rw [pow_zero];exact hV p hp h⟩
    exact ⟨1,by rw [pow_one,(hh p hp h).resolve_left h'];exact hr⟩
  refine ⟨5,Or.inl rfl,?_⟩
  intro p hp h
  rcases h with h|⟨h,h'⟩
  · exact ⟨0,by rw [pow_zero];exact hV p hp h⟩
  exact ⟨1,by rw [pow_one,(hh p hp h).resolve_right h']⟩

abbrev stepFamily117 : ℕ := 3212615659208

theorem progressionFamily117 {a b d v r u : ℕ}
    (ed : d=1+stepFamily117*(2+3*b))
    (ev : v=d+5*stepFamily117*(2+3*a))
    (er : r=6710887*d+3*stepFamily117*(2+3*a))
    (eu : u=v+2^24*d) (hd : d.Prime) (hv : v.Prime) (hr : r.Prime) :
    u.Coprime v ∧ 3*97∣u ∧ d ≡ u [MOD 8] ∧ 2*u+v=5*r ∧
    (pool114 u v).Coprime 6533 ∧ r ≡ 6710887 [MOD modulusFamily117^2] ∧
    coverFamily117 u v ∧ ¬match113 u v := by
  unfold stepFamily117 at ed ev er
  have hD : u-v+(v-u)=2^24*d := by omega
  have hE : 2*u+v=5*r := by omega
  have h1 : u ≡ 16777217 [MOD modulusFamily117] := by unfold Nat.ModEq modulusFamily117;omega
  have h2 : v ≡ 1 [MOD modulusFamily117] := by unfold Nat.ModEq modulusFamily117;omega
  have h3 : r ≡ 6710887 [MOD modulusFamily117^2] := by unfold Nat.ModEq modulusFamily117;omega
  have hc : u.Coprime v := by
    apply Nat.coprime_of_dvd
    intro p hp hpu hpv
    have ep := (Nat.prime_dvd_prime_iff_eq hp hv).mp hpv
    subst p
    have h : v∣u-v := Nat.dvd_sub hpu (dvd_refl _)
    rw [show u-v=2^24*d by omega] at h
    rcases hv.dvd_mul.mp h with h|h
    · have h' := Nat.le_of_dvd (by decide : 0<2) (hv.dvd_of_dvd_pow h)
      omega
    have h' := Nat.le_of_dvd hd.pos h
    omega
  have hcov : coverFamily117 u v := by
    apply sufficientFamily117 h1 h2 (h3.of_dvd (by decide)) hr hE
    · intro p hp h
      rwa [(Nat.prime_dvd_prime_iff_eq hp hv).mp h]
    intro p hp h
    rw [hD] at h
    rcases hp.dvd_mul.mp h with h|h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    right
    rw [(Nat.prime_dvd_prime_iff_eq hp hd).mp h]
    unfold Nat.ModEq modulusFamily117
    omega
  have he : pool114 u v ≡ pool114 16777217 1 [MOD 6533] := by
    have hD' : u-v+(v-u) ≡ 16777217-1+(1-16777217) [MOD modulusFamily117] := by
      unfold Nat.ModEq modulusFamily117;omega
    exact (((h1.mul h2).mul hD').mul ((h1.mul_left 2).add h2)).of_dvd (by decide)
  exact ⟨hc,by omega,by unfold Nat.ModEq;omega,hE,he.gcd_eq.trans (by decide),h3,hcov,
    excludeFamily117 (by omega) hv.pos hc hcov⟩

end Stage117
