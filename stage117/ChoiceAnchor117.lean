import CompareAnchor117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2400000

def profileAnchor117 {u v : ℕ} (f : triple116 u v) (h z w : ℕ) (s t : Bool) :=
  ∀ i : Fin 3,
    if (if i.val=1 then s else if (f i).val=3 then t else false) then
      (f i).val^h∣z+w+(3-i.val)
    else z ≡ w [MOD (f i).val^h]

def witnessAnchor117 {u v : ℕ} (f : triple116 u v) (M z : ℕ) :=
  layer114 u v M z ∧ ∀ i : Fin 3, ∀ e : ℕ,
    (f i).val^e∣M → (f i).val^e∣target114 z u v i.val

theorem choiceAnchor117 {u v M N h z w : ℕ} {f : triple116 u v}
    (hv : 0<v) (hc : u.Coprime v) (hf : anchors116 u v f) (hh : 0<h)
    (hm : (pool114 u v)^(2*h)∣M) (hn : (pool114 u v)^(2*h)∣N)
    (hz : witnessAnchor117 f M z) (hw : witnessAnchor117 f N w) :
    ∃ b : Bool × Bool, profileAnchor117 f h z w b.1 b.2 := by
  classical
  let direct := fun i : Fin 3 => z ≡ w [MOD (f i).val^h]
  let S := ¬direct 1
  let T := ∃ i : Fin 3, i.val≠1 ∧ (f i).val=3 ∧ ¬direct i
  refine ⟨(decide S,decide T),?_⟩
  intro i
  have hd := pow_dvd_pow_of_dvd ((hf.2 i).2.trans (baseDvd114 _ _ _)) (2*h)
  have hp := dvd_pow_self (f i).val (by omega : 2*h≠0)
  have hs := rowAnchor117 hv hc hz.1 hw.1 (by omega : i.val≤2) (hf.2 i).1
      (hp.trans (hd.trans hm)) (hp.trans (hd.trans hn)) hh
      (hz.2 i _ (hd.trans hm)) (hw.2 i _ (hd.trans hn))
  have he : (if i.val=1 then decide S else if (f i).val=3 then decide T else false)=true ↔
      ¬direct i := by
    by_cases h1 : i.val=1
    · have hie : i=1 := Fin.ext h1
      rw [if_pos h1,hie]
      exact decide_eq_true_iff
    rw [if_neg h1]
    by_cases h3 : (f i).val=3
    · rw [if_pos h3,decide_eq_true_iff]
      refine ⟨?_,fun h => ⟨i,h1,h3,h⟩⟩
      rintro ⟨j,_,hj,hj'⟩
      rwa [hf.1 (Fin.ext (h3.trans hj.symm))]
    rw [if_neg h3]
    have hx : direct i := hs.resolve_right (fun h => h3 (h.1.resolve_left h1))
    simp [hx]
  change if (if i.val=1 then decide S else if (f i).val=3 then decide T else false)=true then
      (f i).val^h∣z+w+(3-i.val) else direct i
  by_cases hx : direct i
  · rwa [if_neg (fun h => he.mp h hx)]
  rw [if_pos (he.mpr hx)]
  exact (hs.resolve_left hx).2

end Stage117
