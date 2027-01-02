import Finite117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

def boundedMatch117 (u v M : ℕ) :=
  ∃ x y : ℕ, 0<x ∧ x<y ∧ (∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) ∧
    v*(y-x)=u*block95 x ∧ u*(x*(x+1))+v≤v*M ∧
    ∃ i : ℕ, i≤2 ∧ num112 x y i∣M

theorem bounded117 {u v M W : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hm : 0<M) (hd : pool114 u v∣M)
    (hw : 0<W) (hco : (pool114 u v).Coprime W)
    (hf : ∀ f : triple116 u v, anchors116 u v f → ¬rooted116 u v f (M*W))
    (h : match113 u v) : boundedMatch117 u v M := by
  obtain ⟨x,y,hx,hxy,hs,he⟩ := h
  obtain ⟨i,hi,hn,ht,_⟩ := tight116 hx hxy hs hu hv hc he (Nat.mul_pos hm hw)
    (hd.trans (dvd_mul_right _ _)) hf
  have hn' := (normalize114 hx hxy hs hu hv hc he hi).2.2
  have hcp : (num112 x y i).Coprime W := by
    apply Nat.coprime_of_dvd
    intro q hq h1 h2
    have hh := Nat.dvd_gcd ((hn'.2 q hq h1).trans (baseDvd114 _ _ _)) h2
    rw [hco.gcd_eq_one] at hh
    exact hq.not_dvd_one hh
  have hnm := hcp.dvd_of_dvd_mul_right hn
  exact ⟨x,y,hx,hxy,hs,he,ht.trans
    (Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.le_of_dvd hm hnm)),i,hi,hnm⟩

theorem decision117 {u v W b : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hw : 0<W) (hco : (pool114 u v).Coprime W) (hb : valid117 u v (pool114 u v*W) b) :
    complete117 u v (pool114 u v*W) ↔
      boundedMatch117 u v ((pool114 u v)^(4*b)) ∨
      ∃ f : triple116 u v, anchors116 u v f ∧ rooted116 u v f ((pool114 u v*W)^(4*b)) := by
  let P := pool114 u v
  let A := P*W
  have hp := (poolSize114 hu hv hne).1
  have hp0 : 0<P := lt_of_lt_of_le (by decide) hp
  have hA := Nat.mul_pos hp0 hw
  have hd : P∣A := dvd_mul_right _ _
  have h4 : 0<4*b := Nat.mul_pos (by decide) hb.2.1
  have hd' := hd.trans (dvd_pow_self _ h4.ne')
  constructor
  · intro H
    by_cases h : ∃ f : triple116 u v, anchors116 u v f ∧ rooted116 u v f (A^(4*b))
    · exact Or.inr h
    push Not at h
    left
    apply bounded117 hu hv hc (pow_pos hp0 _) (dvd_pow_self _ h4.ne') (pow_pos hw (4*b))
      (hco.pow_right _) (by rwa [←mul_pow])
    let k := 4*b+(precision116 u v (A^(4*b))+2)
    have hk : 0<k := Nat.add_pos_left h4 _
    obtain ⟨z,hz⟩ := H (A^k) ⟨pow_pos hA _,fun _ hq d => hq.dvd_of_dvd_pow d⟩
      (hd.trans (dvd_pow_self _ hk.ne'))
    have hm := pow_dvd_pow A (show 4*b≤k from Nat.le_add_right _ _)
    rcases branch116 hu hv hc hne hA hd (pow_pos hA (4*b)) (pow_pos hA k)
        (Nat.le_add_left _ _) (dvd_refl _) hm hz with ht|ht
    · obtain ⟨_,_,hx⟩ := ht
      exact recover114 hu hv hc hne hx
    obtain ⟨f,hf,hr⟩ := anchorsAt116 (pow_pos hA _) hd'
      (down116 (pow_pos hA _) hd' hm (pow_pos hA k) hz) ht
    exact (h f hf hr).elim
  rintro (⟨x,y,hx,hxy,hs,he,_⟩|⟨f,hf,hr⟩) N hN hn
  · exact ⟨x,layer114_of_match hx hxy hs hu hv hc he hN.1 hn Nat.ModEq.rfl⟩
  obtain ⟨w,hl,_⟩ := (finiteRoot117 hu hv hc hne hA hd hb hf).mp hr N hN hn
  exact ⟨w,hl⟩

end Stage117
