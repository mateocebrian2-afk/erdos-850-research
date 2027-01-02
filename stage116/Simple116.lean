import Raise116

namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

theorem simple116 {u v A p : ℕ} (hA : 0<A) (hd : pool114 u v∣A)
    (hp : p.Prime) (hpA : ¬p∣A) (ht : ¬p∣A.totient)
    (hw : ∀ q : ℕ, q.Prime → q∣(u-v+(v-u))*(2*u+v) → ¬ q^(p-1) ≡ 1 [MOD p^2]) :
    capLift116 u v A p=1 := by
  apply le_antisymm _ (le_max_left _ _)
  apply max_le le_rfl
  apply Finset.sup_le
  intro q hq
  obtain ⟨hq,hqd,_⟩ := Nat.mem_primeFactors.mp hq
  have hqa : q∣A := by
    refine hqd.trans (dvd_trans ?_ hd)
    unfold pool114
    rw [mul_assoc (u*v)]
    exact dvd_mul_left _ _
  have hq' := hp.coprime_iff_not_dvd.mpr (fun h => hpA (h.trans hqa))
  have hf : q^(p-1) ≡ 1 [MOD p] := by
    rw [←Nat.totient_prime hp]
    exact Nat.ModEq.pow_totient hq'.symm
  have ht' : ¬p∣q^(p-1) := fun h => hpA ((hp.dvd_of_dvd_pow h).trans hqa)
  have he := killReverse114 hp (by decide : 0<2) ht' (Or.inr hf) (hw q hq hqd) (f:=A.totient)
  let a := q^((p-1)*A.totient)
  have ha : 1<a := Nat.one_lt_pow
    (Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (Nat.totient_pos.mpr hA)).ne' hq.one_lt
  change (a-1).factorization p≤1
  by_contra! h
  have hh : p^2∣a-1 := (pow_dvd_pow _ (show 2≤(a-1).factorization p from h)).trans
    (Nat.ordProj_dvd (a-1) p)
  apply ht
  apply he
  rw [one_pow,←pow_mul]
  exact ((Nat.modEq_iff_dvd' ha.le).mpr hh).symm

theorem single116 {u v A p : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (ha : 0<A) (hd : pool114 u v∣A) (hp : p.Prime) (hpA : ¬p∣A)
    (ht : ¬p∣A.totient)
    (hw : ∀ q : ℕ, q.Prime → q∣(u-v+(v-u))*(2*u+v) → ¬ q^(p-1) ≡ 1 [MOD p^2]) :
    (∀ k : ℕ, 0<k → ∃ z : ℕ, layer114 u v (A^k*p) z) ↔
    (∀ h : ℕ, 0<h → ∃ z : ℕ, ∀ d : ℕ, layer114 u v (A^h*p^d) z) := by
  simpa only [simple116 ha hd hp hpA ht hw,pow_one] using cutoff116 hu hv hc hne ha hd hp hpA

end Stage116
