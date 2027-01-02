import AttachRank117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2300000

/-- A new prime cannot eliminate this rooted class if every three cosets
of the indicated subgroups have a common lower value. -/
theorem surviveRank117 {u v M p : ℕ} {f : triple116 u v}
    (hv : 0<v) (hM : 0<M) (hd : pool114 u v∣M) (hp : p.Prime) (hpM : ¬p∣M)
    (hf : anchors116 u v f) (hr : rooted116 u v f M)
    (hfit : ∀ a : Fin 3 → ℕ, (∀ i, ¬p∣a i) → ∃ x : ℕ, ∀ i : Fin 3, ∃ e : ℕ,
      a i * ((f i).val^(outside116 M (f i).val).totient)^e ≡ poly112 x u v i.val [MOD p]) :
    rooted116 u v f (M*p) := by
  obtain ⟨z,hl,hz⟩ := hr
  obtain ⟨n,hn⟩ := values116 hM hd hl
  have hq (i : Fin 3) : (f i).val∣M := (hf.2 i).2.trans ((baseDvd114 _ _ _).trans hd)
  have hc (i : Fin 3) : ¬p∣value116 z u v i.val (n i.val) := by
    intro h
    apply hpM
    rcases hp.dvd_mul.mp h with h|h
    · have hvM : v∣M := by
        refine dvd_trans ?_ hd
        unfold pool114
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
      exact h.trans ((Nat.gcd_dvd_right _ _).trans hvM)
    exact ((hn i.val (by omega)).1.2 _ hp h).trans ((baseDvd114 _ _ _).trans hd)
  obtain ⟨x,hx⟩ := hfit _ hc
  have he (j : ℕ) (hj : j≤2) : ∃ t : ℕ, supported114 (base114 u v j) t ∧
      t ≡ target114 z u v j [MOD M] ∧ value116 z u v j t ≡ poly112 x u v j [MOD p] := by
    let i : Fin 3 := ⟨j,by omega⟩
    let q := (f i).val
    let d := M.factorization q
    let b := q^(outside116 M q).totient
    obtain ⟨e,he⟩ := hx i
    have hqp : q.Prime := (hf.2 i).1
    have hqd : q^d∣M := Nat.ordProj_dvd M q
    have hqn : q^d∣n j := ((hn j hj).2.dvd_iff hqd).mpr (hz i d hqd)
    refine ⟨n j*b^e,⟨Nat.mul_pos (hn j hj).1.1 (pow_pos (pow_pos hqp.pos _) _),?_⟩,?_,?_⟩
    · intro l hpl h
      rcases hpl.dvd_mul.mp h with h|h
      · exact (hn j hj).1.2 _ hpl h
      exact (hpl.dvd_of_dvd_pow (hpl.dvd_of_dvd_pow h)).trans (hf.2 i).2
    · have hb : b ≡ 1 [MOD outside116 M q] :=
        Nat.ModEq.pow_totient (Nat.coprime_ordCompl hqp hM.ne')
      have h := (hb.pow e).mul_left' (q^d)
      unfold outside116 at h
      rw [one_pow,Nat.mul_div_cancel' hqd,mul_one] at h
      apply Nat.ModEq.trans _ (hn j hj).2
      obtain ⟨r,er⟩ := hqn
      rw [er,mul_comm (q^d),mul_assoc]
      exact h.mul_left r
    unfold value116 at he ⊢
    rw [←mul_assoc]
    exact he
  obtain ⟨w,hw,_,hw'⟩ := attachRank117 hv hM hd hp hpM hl he
  refine ⟨w,hw',?_⟩
  intro i e hd'
  have hc' : (f i).val.Coprime p :=
    ((hp.coprime_iff_not_dvd.mpr hpM).of_dvd_right (hq i)).symm
  have hm := (hc'.pow_left e).dvd_of_dvd_mul_right hd'
  exact ((project114 hv hw).2.dvd_iff hm).mpr (hz i e hm)

end Stage117

