import CapLift116

/-! A single external cutoff suffices simultaneously for every height
of the original modulus and for every lower representative. -/
namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2300000

def capLift116 (u v A p : ℕ) :=
  max 1 (((u-v+(v-u))*(2*u+v)).primeFactors.sup
    fun q => (q^((p-1)*A.totient)-1).factorization p)

theorem coverLift116 {u v A M p h z : ℕ} (hA : 0<A) (hd : pool114 u v ∣ A)
    (hM : 0<M) (hdiv : M∣A^h) (hdM : pool114 u v ∣ M)
    (hp : p.Prime) (hpA : ¬p∣A) (ho : Odd p)
    (hs : ∀ i : ℕ, i≤2 → ∃ q : ℕ, saturatedLift116 (base114 u v i) M
      (target114 z u v i) q)
    (hl : layer114 u v (M*p^(capLift116 u v A p)) z) (d : ℕ) :
    layer114 u v (M*p^d) z := by
  have hn : ¬p∣M := fun r => hpA (hp.dvd_of_dvd_pow (r.trans hdiv))
  apply layerLift116 hM hdM hp hn ho
    (Nat.succ_le_iff.mp (le_max_left 1 _)) _ hl d
  intro i hi
  obtain ⟨q,hq⟩ := hs i hi
  have hb := (baseDvd114 u v i).trans hd
  obtain ⟨⟨hpos,hw⟩,_⟩ := criticalLift116 hM ((baseDvd114 _ _ i).trans hdM) hp hn hq
  refine ⟨_,hpos,?_,hw⟩
  apply (indexBoundLift116 hA hM hdiv hp hpA hq.1 (hq.2.1.trans hb)).trans
  apply le_max_of_le_right
  have hf : (u-v+(v-u))*(2*u+v) ∣ A := by
    refine dvd_trans ?_ hd
    unfold pool114
    rw [mul_assoc (u*v)]
    exact dvd_mul_left _ _
  have hg : base114 u v i ∣ (u-v+(v-u))*(2*u+v) := by
    unfold base114
    split
    · exact dvd_mul_right _ _
    exact dvd_mul_left _ _
  have hm := Nat.mem_primeFactors.mpr ⟨hq.1,hq.2.1.trans hg,
    (Nat.pos_of_dvd_of_pos hf hA).ne'⟩
  exact Finset.le_sup (f:=fun q : ℕ => (q^((p-1)*A.totient)-1).factorization p) hm

theorem uniformLift116 {u v A p h z : ℕ} (hA : 0<A) (hd : pool114 u v ∣ A)
    (hp : p.Prime) (hpA : ¬p∣A) (ho : Odd p) (hh : 0<h)
    (hs : ∀ i : ℕ, i≤2 → ∃ q : ℕ, saturatedLift116 (base114 u v i) (A^h)
      (target114 z u v i) q)
    (hl : layer114 u v (A^h*p^(capLift116 u v A p)) z) (d : ℕ) :
    layer114 u v (A^h*p^d) z := by
  exact coverLift116 hA hd (pow_pos hA h) (dvd_refl _)
    (hd.trans (dvd_pow_self _ hh.ne')) hp hpA ho hs hl d

end Stage116
