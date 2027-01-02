import ColumnRank117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2300000

private theorem sumAxisRank117 {V : Type*} [AddCommGroup V] (f : Fin 3 → V) :
    (∑ i, axisRank117 i (f i))=f := by
  funext j
  simp [Finset.sum_apply,axisRank117]

/-- Every solution of a lifted layer gives the same internal character vector
and an external vector in its fiber. The number of auxiliary coordinates in
the two character spaces is unrestricted. -/
theorem layerRank117 {K A B : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] {z w u v s m M : ℕ} {α : ℕ → A} {β : ℕ → B}
    (hv : 0<v) (hM : 0<M) (hd : pool114 u v∣M) (hs : s∣pool114 u v) (hm : m∣M)
    (hz : w ≡ z [MOD v*pool114 u v]) (hl : layer114 u v M w)
    (ha : charRank117 (baseRank117 u v) s α) (hb : charRank117 (baseRank117 u v) m β) :
    (recordsRank117 z u v α,recordsRank117 w u v β) ∈
      Submodule.span K (Set.range (columnRank117 z u v α β)) := by
  have hP := Nat.pos_of_dvd_of_pos hd hM
  have hz' := direct116 hP (dvd_refl _) hv hz (down116 hP (dvd_refl _) hd hM hl)
  let V := Submodule.span K (Set.range (columnRank117 z u v α β))
  let f := recordsRank117 z u v α
  let g := recordsRank117 w u v β
  have hh (i : Fin 3) : (axisRank117 i (f i),axisRank117 i (g i)) ∈ V := by
    obtain ⟨n,hn,he,_⟩ := stableRank117 hv hM hd hz hl i
    have e1 : α n=f i := ha.2.2 _ _
      (((he.of_dvd hd).trans (project114 hv hz).2).of_dvd hs)
    have e2 : β n=g i := hb.2.2 _ _ (he.of_dvd hm)
    rw [←e1,←e2]
    exact columnHitRank117 hP hz' ha hb i hn
  have hsum : (∑ i, (axisRank117 i (f i),axisRank117 i (g i))) ∈ V :=
    V.sum_mem (fun i _ => hh i)
  have he : (∑ i, (axisRank117 i (f i),axisRank117 i (g i)))=(f,g) := by
    apply Prod.ext
    · simpa only [Prod.fst_sum] using sumAxisRank117 f
    simpa only [Prod.snd_sum] using sumAxisRank117 g
  rwa [he] at hsum

end Stage117

