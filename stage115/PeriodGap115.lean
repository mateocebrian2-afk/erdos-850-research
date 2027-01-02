import DataGap115

/-! The two possible losses complement one another. Together the
endpoint excess and the actual central period recover the full index. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 2300000

theorem periodGap115 {n d N : ℕ} (hN : 0<N) (hdn : d<n)
    (hnN : n.Coprime N)
    (hp : ∀ p : ℕ, p.Prime → p∣N → p∣n-d) (f : ℕ) :
    let R := restGap115 N (n-d)
    (Odd N ∨ 4∣n-d → (n^f ≡ d^f [MOD N] ↔ R∣f)) ∧
    (n^f ≡ d^f [MOD N] → R∣f*(n+d)) ∧
    (R∣f → n^f ≡ d^f [MOD N]) := by
  intro R
  have hh (p : ℕ) (hpp : p.Prime) (hd : p∣N) : n ≡ d [MOD p] :=
    ((Nat.modEq_iff_dvd' hdn.le).mpr (hp p hpp hd)).symm
  have hper (k : ℕ) : N∣k*(n-d) ↔ R∣k := periodOrder115 hN k
  have exact' (h : Odd N ∨ 4∣n-d) (k : ℕ) : n^k ≡ d^k [MOD N] ↔ R∣k := by
    rcases h with h|h
    · exact (lteOrder115 h hdn hnN hh k).trans (hper k)
    exact (evenOrder115 h hdn hnN hh k).trans (hper k)
  have sq_sub_sq : n^2-d^2=(n+d)*(n-d) := by
    have hh' : n^2=(n+d)*(n-d)+d^2 := by
      conv => lhs;rw [←Nat.sub_add_cancel hdn.le]
      conv => rhs;lhs;lhs;lhs;rw [←Nat.sub_add_cancel hdn.le]
      ring
    exact Nat.sub_eq_of_eq_add hh'
  refine ⟨fun h => exact' h f,?_,?_⟩
  · intro h
    rcases Nat.even_or_odd N with he|ho
    · have h2 := hp 2 Nat.prime_two (even_iff_two_dvd.mp he)
      have hd : 4∣n^2-d^2 := by
        rw [sq_sub_sq]
        exact Nat.mul_dvd_mul (show 2∣n+d by omega) h2
      have hsq : (n^2)^f ≡ (d^2)^f [MOD N] := by
        simpa only [←pow_mul,mul_comm f] using h.pow 2
      have hf := (evenOrder115 hd (Nat.pow_lt_pow_left hdn (by decide)) (hnN.pow_left 2)
        (fun p h' hm => (hh p h' hm).pow 2) f).mp hsq
      rw [sq_sub_sq,←mul_assoc] at hf
      exact (hper _).mp hf
    exact dvd_mul_of_dvd_left ((exact' (Or.inl ho) f).mp h) _
  intro h
  have hd := (hper _).mpr h
  rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hdn.le f),
    Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hpp hk
  by_cases hk0 : k=0
  · simp [hk0]
  have hpm := (dvd_pow_self p hk0).trans hk
  have hu : ¬p∣n := fun h' => hpp.not_dvd_one
    (hnN.gcd_eq_one ▸ Nat.dvd_gcd h' hpm)
  have he := hp p hpp hpm
  rw [pow_dvd_iff_le_emultiplicity]
  have hv := (pow_dvd_iff_le_emultiplicity).mp (hk.trans hd)
  rw [emultiplicity_mul hpp.prime,add_comm] at hv
  by_cases h2 : p=2
  · subst p
    have hh2 : 4∣n^2-d^2 := by
      rw [sq_sub_sq]
      exact Nat.mul_dvd_mul (show 2∣n+d by omega) he
    by_cases h4 : 4∣n-d
    · exact pow_dvd_iff_le_emultiplicity.mp (hk.trans
        ((Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hdn.le f)).mp
          (((exact' (Or.inr h4) f).mpr h).symm)))
    rcases Nat.even_or_odd f with ⟨b,hb⟩|ho
    · have hd' : N∣b*(n^2-d^2) := by
        apply hd.trans
        rw [hb,sq_sub_sq,←mul_assoc]
        exact Nat.mul_dvd_mul (show b+b∣b*(n+d) by
          rw [←two_mul,mul_comm b]
          exact Nat.mul_dvd_mul (show 2∣n+d by omega) (dvd_refl _)) (dvd_refl _)
      have hpow := (evenOrder115 hh2 (Nat.pow_lt_pow_left hdn (by decide)) (hnN.pow_left 2)
        (fun q h' hm => (hh q h' hm).pow 2) b).mpr hd'
      rw [←pow_mul,←pow_mul,two_mul,←hb] at hpow
      exact pow_dvd_iff_le_emultiplicity.mp (hk.trans
        ((Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hdn.le f)).mp hpow.symm))
    have hcd : (2^k).Coprime f := (Nat.prime_two.coprime_iff_not_dvd.mpr
      (by obtain ⟨b,hb⟩ := ho;omega)).pow_left _
    have hkd := hcd.dvd_of_dvd_mul_left (hk.trans hd)
    exact pow_dvd_iff_le_emultiplicity.mp
      ((Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hdn.le f)).mp
        (((Nat.modEq_iff_dvd' hdn.le).mpr hkd).pow f))
  rw [Nat.emultiplicity_pow_sub_pow hpp (hpp.odd_of_ne_two h2) he hu f]
  exact hv

end Stage115
