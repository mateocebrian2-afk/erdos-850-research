import Branch116

namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

abbrev triple116 (u v : ℕ) := Fin 3 → Fin (pool114 u v+1)

def anchors116 (u v : ℕ) (f : triple116 u v) :=
  Function.Injective f ∧ ∀ i : Fin 3, (f i).val.Prime ∧ (f i).val∣base114 u v i.val

def rooted116 (u v : ℕ) (f : triple116 u v) (M : ℕ) :=
  ∃ z : ℕ, layer114 u v M z ∧ ∀ i : Fin 3, ∀ e : ℕ,
    (f i).val^e∣M → (f i).val^e∣target114 z u v i.val

theorem anchorsAt116 {u v M z : ℕ} (hm : 0<M) (hd : pool114 u v∣M)
    (hl : layer114 u v M z) (hf : full116 u v M z) :
    ∃ f : triple116 u v, anchors116 u v f ∧ rooted116 u v f M := by
  have hp0 := Nat.pos_of_dvd_of_pos hd hm
  have hs (i : Fin 3) : ∃ q : ℕ, saturatedLift116 (base114 u v i.val) M
      (target114 z u v i.val) q := hf i.val (by omega)
  choose q hq using hs
  have hp (i : Fin 3) := (hq i).2.1.trans (baseDvd114 _ _ _)
  let f : triple116 u v := fun i => ⟨q i,Nat.lt_succ_of_le (Nat.le_of_dvd hp0 (hp i))⟩
  have hg (i : Fin 3) (e : ℕ) (he : q i^e∣M) : q i^e∣(target114 z u v i.val).gcd M := by
    apply ((hq i).2.2.pow_left e).dvd_of_dvd_mul_right
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  refine ⟨f,⟨?_,fun i => ⟨(hq i).1,(hq i).2.1⟩⟩,z,hl,
    fun i e h => (hg i e h).trans (Nat.gcd_dvd_left _ _)⟩
  have hg' (i : Fin 3) : q i∣(target114 z u v i.val).gcd M := by
    simpa only [pow_one] using hg i 1 (by rw [pow_one];exact (hp i).trans hd)
  intro i j he
  have he' : q i=q j := congrArg Fin.val he
  by_contra hn
  have hh := Nat.dvd_gcd (hg' i) (he'.symm ▸ hg' j : q i∣(target114 z u v j.val).gcd M)
  rw [(hl.2.2 _ _ (by omega : i.val≤2) (by omega : j.val≤2) (by omega)).gcd_eq_one] at hh
  exact (hq i).1.not_dvd_one hh

theorem rootedDown116 {u v M N : ℕ} {f : triple116 u v}
    (hm : 0<M) (hd : pool114 u v∣M) (hn : 0<N) (hmn : M∣N)
    (h : rooted116 u v f N) : rooted116 u v f M := by
  obtain ⟨z,hl,hz⟩ := h
  exact ⟨z,down116 hm hd hmn hn hl,fun i e he => hz i e (he.trans hmn)⟩

end Stage116
