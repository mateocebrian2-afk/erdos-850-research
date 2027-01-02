import Coset118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

/-- Only the residue z modulo vM is enumerated. The exterior variable has
been eliminated. Representatives are universally quantified to permit the
choice of one arbitrary witness for each internal row. -/
def hit118 {u v : ℕ} (f : triple116 u v) (M C : ℕ) :=
  ∃ z : ℕ, z<v*M ∧ witnessAnchor117 f M z ∧
    ∀ n : ℕ → ℕ, reps118 u v M z n → meets118 u v M z C n

theorem exact118 {u v M C : ℕ} {f : triple116 u v}
    (hv : 0<v) (hm : 0<M) (hd : pool114 u v∣M) (hC : 0<C) (hc : M.Coprime C)
    (hf : anchors116 u v f) : rooted116 u v f (M*C) ↔ hit118 f M C := by
  constructor
  · rintro ⟨w,hl,hr⟩
    let z := w%(v*M)
    have hw : w ≡ z [MOD v*M] := (Nat.mod_modEq w (v*M)).symm
    have H := down116 hm hd (dvd_mul_right _ _) (Nat.mul_pos hm hC) hl
    refine ⟨z,Nat.mod_lt _ (Nat.mul_pos hv hm),⟨direct116 hm hd hv hw H,?_⟩,
      fun n hn => meetsOf118 hv hm hd hC hc hn hw hl⟩
    intro i e d
    exact ((project114 hv hw).2.dvd_iff d).mp (hr i e (dvd_mul_of_dvd_left d _))
  rintro ⟨z,_,hz,h⟩
  obtain ⟨n,hn⟩ := values116 hm hd hz.1
  obtain ⟨w,_,hw⟩ := (meetsIff118 hv hm hd hC hc hf hz (n:=n) hn).mp (h n hn)
  exact ⟨w,hw⟩

theorem exactSupport118 {u v A W b : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hA : 0<A) (hd : pool114 u v∣A) (hw : 0<W) (hco : A.Coprime W)
    (hb : valid117 u v (A*W) b) (hf : anchors116 u v f) :
    persists117 f (A*W) ↔ hit118 f (A^(4*b)) (W^(4*b)) := by
  have hh := Nat.mul_pos (by decide : 0<4) hb.2.1
  unfold persists117
  rw [←finiteRoot117 hu hv hc hne (Nat.mul_pos hA hw) (hd.trans (dvd_mul_right _ _)) hb hf,
    mul_pow]
  exact exact118 hv (pow_pos hA _) (hd.trans (dvd_pow_self _ hh.ne')) (pow_pos hw _)
    ((hco.pow_left _).pow_right _) hf

theorem exactRegular118 {u v A p b : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hA : 0<A) (hd : pool114 u v∣A) (hp : p.Prime) (hpA : ¬p∣A)
    (hb : valid117 u v (A*p) b) (hf : anchors116 u v f) (hr : regular117 f A p) :
    persists117 f (A*p) ↔ hit118 f (A^(4*b)) p := by
  have hh := Nat.mul_pos (by decide : 0<4) hb.2.1
  rw [regularTest117 hu hv hc hne hA hd hp hpA hb hf hr]
  exact exact118 hv (pow_pos hA _) (hd.trans (dvd_pow_self _ hh.ne')) hp.pos
    ((hp.coprime_iff_not_dvd.mpr hpA).symm.pow_left _) hf

end Stage118
