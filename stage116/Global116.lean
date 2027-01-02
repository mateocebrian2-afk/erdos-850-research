import Joint116

namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

theorem split116 {N : ℕ} (P : ℕ) (hn : 0<N) :
    ∃ h W : ℕ, 0<h ∧ 0<W ∧ P.Coprime W ∧ N∣P^h*W := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases he : N=1
    · subst N
      exact ⟨1,1,by decide,by decide,Nat.coprime_one_right _,one_dvd _⟩
    obtain ⟨q,hq,hqn⟩ := Nat.exists_prime_and_dvd he
    obtain ⟨h,W,hh,hw,hc,hd⟩ := ih _ (Nat.div_lt_self hn hq.one_lt)
      (Nat.div_pos (Nat.le_of_dvd hn hqn) hq.pos)
    by_cases hqP : q∣P
    · refine ⟨h+1,W,by omega,hw,hc,?_⟩
      have ht := Nat.mul_dvd_mul hd hqP
      rw [Nat.div_mul_cancel hqn,mul_right_comm] at ht
      rwa [pow_succ]
    refine ⟨_,W*q,hh,Nat.mul_pos hw hq.pos,hc.mul_right
      (hq.coprime_iff_not_dvd.mpr hqP).symm,?_⟩
    have ht := Nat.mul_dvd_mul hd (dvd_refl q)
    rwa [Nat.div_mul_cancel hqn,mul_assoc] at ht

theorem global116 {u v : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) :
    (∀ N : ℕ, 0<N → pool114 u v∣N → ∃ z : ℕ, layer114 u v N z) ↔
      ∀ W : ℕ, 0<W → (pool114 u v).Coprime W → passes116 u v (packet116 u v W) := by
  have hp := (poolSize114 hu hv hne).1
  have hp0 : 0<pool114 u v := by omega
  constructor
  · intro H W hw _ h hh
    exact H _ (Nat.mul_pos (pow_pos hp0 _) (packetSpec116 u v hw).1.1)
      (dvd_mul_of_dvd_left (dvd_pow_self _ hh.ne') _)
  intro H N hn hd
  obtain ⟨h,W,hh,hw,hco,hdiv⟩ := split116 (pool114 u v) hn
  obtain ⟨z,hz⟩ := (joint116 hu hv hc hne hw hco).mp (H W hw hco)
    W ⟨hw,fun _ _ h => h⟩ h hh
  exact ⟨z,down116 hn hd hdiv (Nat.mul_pos (pow_pos hp0 _) hw) hz⟩

end Stage116
