import Rebuild116

namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

theorem evenPool116 (u v : ℕ) : 2∣pool114 u v := by
  unfold pool114
  by_cases hv : 2∣v
  · exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_right _ _) hv) _
  by_cases hu : 2∣u
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hu _) _) _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega) _) _

theorem direct116 {u v M z w : ℕ} (hM : 0<M) (hd : pool114 u v∣M)
    (hv : 0<v) (hz : z ≡ w [MOD v*M]) (hl : layer114 u v M z) :
    layer114 u v M w := by
  apply changeLayer116 hM hd hv (fun _ _ h => h) (fun _ _ h => h) hz hl
  intro i hi
  have he (t : ℕ) := exactScreen114 (t:=t) hM (fun _ _ h => h.trans ((baseDvd114 u v i).trans hd))
  obtain ⟨n,hs,hn⟩ := (he _).mp (hl.2.1 i hi).1
  exact (he _).mpr ⟨n,hs,hn.trans (project114 hv hz).2⟩

theorem boundary116 {u v M z : ℕ} (hv : 0<v) (hl : layer114 u v M z) :
    (¬z+1 ≡ 0 [MOD v*M]) ∧ 0<z := by
  have ht := (hl.2.1 2 (by decide)).2.1
  have hh (h : poly112 z u v 2 ≡ v [MOD v*M]) : False := by
    have hg := (h.of_dvd (dvd_mul_right v M)).gcd_eq
    rw [Nat.gcd_self] at hg
    have he : target114 z u v 2 ≡ 1 [MOD M] := by
      apply Nat.ModEq.mul_left_cancel' hv.ne'
      unfold target114
      rw [mul_one,hg,Nat.mul_div_cancel' (show v∣poly112 z u v 2 by simpa only [hg] using Nat.gcd_dvd_left (poly112 z u v 2) v)]
      exact h
    rw [he.gcd_eq,Nat.gcd_one_left] at ht
    omega
  constructor
  · intro h
    apply hh
    simpa [poly112] using ((h.mul_left z).mul_left u).add_right v
  by_contra! h
  have he : z=0 := by omega
  apply hh
  simp [poly112,he,Nat.ModEq]

end Stage116
