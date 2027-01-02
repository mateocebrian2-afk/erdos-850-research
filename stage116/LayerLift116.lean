import CriticalLift116

/-! No change in the lower representative or the saturated supports.
The external modulus may be raised to any exponent. -/
namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2300000

theorem layerLift116 {u v M p x b : ℕ} (hM : 0<M) (hd : pool114 u v∣M)
    (hp : p.Prime) (hpM : ¬p∣M) (ho : Odd p) (hb : 0<b)
    (hh : ∀ i : ℕ, i≤2 → ∃ d : ℕ, 0<d ∧ d≤b ∧
        moveLift116 (base114 u v i) M (target114 x u v i) p d)
    (hl : layer114 u v (M*p^b) x) (k : ℕ) :
    layer114 u v (M*p^k) x := by
  let T := target114 x u v
  have hp2 : p≠2 := by rintro rfl;exact Nat.not_even_iff_odd.mpr ho (by decide)
  have he (i : ℕ) (hi : i≤2) : (T i).gcd (M*p^k)=(T i).gcd (M*p^b) := by
    have hc : p.Coprime (T i) := by
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      have hh' := Nat.dvd_gcd h (dvd_mul_of_dvd_right (dvd_pow_self p hb.ne') M)
      exact hpM (((hl.2.1 i hi).1.1.2 p hp hh').trans ((baseDvd114 _ _ i).trans hd))
    rw [Nat.gcd_comm (T i),Nat.gcd_comm (T i),(hc.pow_left k).gcd_mul_right_cancel,
      (hc.pow_left b).gcd_mul_right_cancel]
  refine ⟨hl.1,?_,?_⟩
  · intro i hi
    obtain ⟨hs,hg,hw⟩ := hl.2.1 i hi
    obtain ⟨d,h0,hle,ha⟩ := hh i hi
    refine ⟨?_,by rw [he i hi];exact hg,?_⟩
    · have hB := (baseDvd114 u v i).trans hd
      apply screenLift116 hM hB hp hpM h0 (fun h => (hp2 h).elim) ha _ k
      obtain ⟨n,hn,ht⟩ := (exactScreen114 (Nat.mul_pos hM (pow_pos hp.pos b))
        (fun _ _ h => (h.trans hB).trans (dvd_mul_right _ _))).mp hs
      exact (exactScreen114 (Nat.mul_pos hM (pow_pos hp.pos d))
        (fun _ _ h => (h.trans hB).trans (dvd_mul_right _ _))).mpr
        ⟨n,hn,ht.of_dvd (Nat.mul_dvd_mul (dvd_refl M) (pow_dvd_pow p hle))⟩
    intro l hl' hd'
    apply hw l hl'
    rcases hl'.dvd_mul.mp hd' with h|h
    · exact dvd_mul_of_dvd_left h _
    exact dvd_mul_of_dvd_right ((hl'.dvd_of_dvd_pow h).trans (dvd_pow_self _ hb.ne')) _
  intro i j hi hj hij
  rw [he i hi,he j hj]
  exact hl.2.2 i j hi hj hij

theorem singleLift116 {u v M p x : ℕ} (hM : 0<M) (hd : pool114 u v∣M)
    (hp : p.Prime) (hpM : ¬p∣M) (ho : Odd p)
    (hh : ∀ i : ℕ, i≤2 → ∃ q : ℕ,
        saturatedLift116 (base114 u v i) M (target114 x u v i) q ∧
        ¬p∣(M/((target114 x u v i).gcd M)).totient ∧
        ¬ q^(p-1) ≡ 1 [MOD p^2])
    (hl : layer114 u v (M*p) x) (k : ℕ) :
    layer114 u v (M*p^k) x := by
  apply layerLift116 hM hd hp hpM ho (by decide : 0<1) _ (by rw [pow_one];exact hl) k
  intro i hi
  obtain ⟨q,hq,hφ,hw⟩ := hh i hi
  obtain ⟨⟨hb,ha⟩,he⟩ := criticalLift116 hM ((baseDvd114 u v i).trans hd) hp hpM hq
  exact ⟨_,hb,(he hφ hw).le,ha⟩

end Stage116
