import Correct117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

/-- At most one row can be near a root at p. All lower valuations
can be handled by the selected saturated prime of that row. -/
theorem row117 {A L B q p b d n t w : ℕ} (hA : 0<A) (hL : supported114 A L)
    (hpL : ¬p∣L) (hp : p.Prime) (hq : q.Prime)
    (hqb : q∣B) (hb : 0<b) (hd : 4*b≤d)
    (hr : p≠q → rate117 A p q ≤ b)
    (hs : supported114 B n) (hf : ∀ a : ℕ, q^a∣L*p^d → q^a∣t)
    (ht : n ≡ t [MOD L*p^d]) (hw : t ≡ w [MOD L*p^b])
    (hh : p^(3*b)∣t → p^(d+1)∣w) (he : p∣t → ¬p^(3*b)∣t → t=w) :
    (∃ r : ℕ, supported114 B r ∧ r ≡ w [MOD L*p^(d+1)]) ∧
      ∀ a : ℕ, q^a∣L*p^(d+1) → q^a∣w := by
  have hd0 : 0<d := by omega
  have hpl := dvd_mul_of_dvd_right (dvd_pow_self p hd0.ne') L
  have hwL := hw.of_dvd (dvd_mul_right _ _)
  have htL := ht.of_dvd (dvd_mul_right _ _)
  have hqp (h : p=q) : p^(3*b)∣t := by
    subst q
    exact hf _ (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
  constructor
  · have H : ∃ r : ℕ, supported114 B r ∧ r ≡ n [MOD L] ∧ r ≡ w [MOD p^(d+1)] := by
      by_cases h : p^(3*b)∣t
      · have hpt := (dvd_pow_self p (by omega : 3*b≠0)).trans h
        have hpb := hs.2 p hp ((ht.dvd_iff hpl).mpr hpt)
        exact vanish117 hp hpL hL.1 hs hpb _ (hh h)
      have hne : p≠q := fun heq => h (hqp heq)
      have hn : n.factorization p<3*b := by
        by_contra! hge
        have hh' := (hp.pow_dvd_iff_le_factorization hs.1.ne').mpr hge
        exact h ((ht.dvd_iff (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) L)).mp hh')
      apply correct117 hA hL hpL hp hq hne hqb (hr hne) hs
      · intro a ha
        exact (htL.dvd_iff ha).mpr (hf _ (dvd_mul_of_dvd_left ha _))
      by_cases hpt : p∣t
      · rw [←he hpt h]
        exact ht.of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
      have hpn := fun h' => hpt ((ht.dvd_iff hpl).mp h')
      rw [Nat.factorization_eq_zero_of_not_dvd hpn,zero_add]
      exact (ht.of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) L)).trans
        (hw.of_dvd (dvd_mul_left _ _))
    obtain ⟨r,hs',h1,h2⟩ := H
    exact ⟨r,hs',(Nat.modEq_and_modEq_iff_modEq_mul (hp.coprime_pow_of_not_dvd hpL)).mp
      ⟨h1.trans (htL.trans hwL),h2⟩⟩
  intro a ha
  by_cases h : p=q
  · have hf' := hh (hqp h)
    subst q
    exact (((hp.coprime_iff_not_dvd.mpr hpL).pow_left a).dvd_of_dvd_mul_left ha).trans hf'
  have hc := (Nat.coprime_primes hp hq).mpr h
  have h1 := ((hc.symm.pow_left a).pow_right (d+1)).dvd_of_dvd_mul_right ha
  exact (hwL.dvd_iff h1).mp (hf _ (dvd_mul_of_dvd_left h1 _))

end Stage117
