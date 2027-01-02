import ChoiceUnique119

namespace Stage119
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Stage118
set_option maxHeartbeats 2600000

theorem totalsUnique119 {u v W : ℕ} {X Y : FamilyUnique119 u v}
    (hd : detectUnique119 (pool114 u v)) (hw : 0<W)
    (hc : centerUnique119 X Y W) (L : ℕ) (hl : 0<L)
    (q : ℕ) (hq : q ∈ (pool114 u v).primeFactors) :
    sumUnique119 X L q ≡ sumUnique119 Y L q [MOD L] := by
  let m := 2*L
  have hm := Nat.mul_pos (by decide : 0<2) hl
  have hx (T : FamilyUnique119 u v) : sumUnique119 T m q ≡ sumUnique119 T L q [MOD L] :=
    (compatUnique119 T hl hm (dvd_mul_left _ _) 0 q).add
      (compatUnique119 T hl hm (dvd_mul_left _ _) 2 q)
  by_contra hn
  have hg : ¬sumUnique119 X m q ≡ sumUnique119 Y m q [MOD L] :=
    fun h => hn ((hx X).symm.trans (h.trans (hx Y)))
  obtain ⟨p,hp,hp',hpm,H⟩ := hd _ W hl hw (sumUnique119 X m) (sumUnique119 Y m)
    (sumUnique119 Y m) ⟨q,hq,hg⟩ ⟨q,hq,hg⟩
  have ho : ¬p∣2 := fun hh =>
    hp' (dvd_mul_of_dvd_left (hh.trans (evenPool116 u v)) _)
  rw [←Nat.totient_prime hp] at hpm
  have ht := H _ _ _ (prodSupportUnique119 X p) (prodSupportUnique119 Y p)
    (prodSupportUnique119 Y p) (fun r _ => prodSigUnique119 X hp.pos hm hpm r)
    (fun r _ => prodSigUnique119 Y hp.pos hm hpm r)
    (fun r _ => prodSigUnique119 Y hp.pos hm hpm r)
  exact ht.1 (pairUnique119 X Y hp ho (hc p hp hp')).1

theorem orientUnique119 {u v W : ℕ} {X Y : FamilyUnique119 u v}
    (hd : detectUnique119 (pool114 u v)) (hw : 0<W)
    (hc : centerUnique119 X Y W) :
    (sameUnique119 X Y 0 0 ∧ sameUnique119 X Y 2 2) ∨
    (sameUnique119 X Y 0 2 ∧ sameUnique119 X Y 2 0) := by
  rcases choiceUnique119 hd hw hc with h|h
  · refine Or.inl ⟨h,?_⟩
    intro L hl q hq
    exact Nat.ModEq.add_left_cancel (h L hl q hq) (totalsUnique119 hd hw hc L hl q hq)
  refine Or.inr ⟨h,?_⟩
  intro L hl q hq
  have ht := totalsUnique119 hd hw hc L hl q hq
  unfold sumUnique119 at ht
  rw [add_comm (sigUnique119 Y L 0 q)] at ht
  exact Nat.ModEq.add_left_cancel (h L hl q hq) ht

end Stage119
