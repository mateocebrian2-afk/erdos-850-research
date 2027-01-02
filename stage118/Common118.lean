import Exact118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

def survives118 {u v : ℕ} (f : triple116 u v) :=
  ∀ M : ℕ, 0<M → pool114 u v∣M → rooted116 u v f M

def test118 {u v : ℕ} (f : triple116 u v) (W : ℕ) :=
  let P := pool114 u v
  let b := depth117 u v (P*W)
  hit118 f (P^(4*b)) (W^(4*b))

theorem testIff118 {u v W : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hw : 0<W) (hco : (pool114 u v).Coprime W) (hf : anchors116 u v f) :
    test118 f W ↔ persists117 f (pool114 u v*W) := by
  have hp := lt_of_lt_of_le (by decide : 0<2) (poolSize114 hu hv hne).1
  exact (exactSupport118 hu hv hc hne hp (dvd_refl _) hw hco
    (depthSpec117 (Nat.mul_pos hp hw) (dvd_mul_right _ _)) hf).symm

theorem testGlobal118 {u v : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) (hf : anchors116 u v f) :
    survives118 f ↔ ∀ W : ℕ, 0<W → (pool114 u v).Coprime W → test118 f W := by
  constructor
  · intro H W hw hco
    exact (testIff118 hu hv hc hne hw hco hf).mpr (fun M hs hd => H M hs.1 hd)
  intro H M hm hd
  obtain ⟨_,W,_,hw,hco,hdiv⟩ := split116 (pool114 u v) hm
  apply (testIff118 hu hv hc hne hw hco hf).mp (H W hw hco) M ⟨hm,?_⟩ hd
  intro p hp h
  exact (hp.dvd_mul.mp (h.trans hdiv)).elim
    (fun e => dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow e) _) (fun e => dvd_mul_of_dvd_right e _)

def obstruction118 (u v W : ℕ) :=
  0<W ∧ (pool114 u v).Coprime W ∧ ∀ f : triple116 u v, anchors116 u v f → ¬test118 f W

theorem common118 {u v : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) :
    (∀ f : triple116 u v, anchors116 u v f → ¬survives118 f) ↔
      ∃ W, obstruction118 u v W := by
  classical
  refine ⟨?_,fun ⟨W,hw,hco,h⟩ f hf H =>
    h f hf ((testGlobal118 hu hv hc hne hf).mp H W hw hco)⟩
  intro h
  let P := pool114 u v
  have hp : 0<P := lt_of_lt_of_le (by decide : 0<2) (poolSize114 hu hv hne).1
  have hh (f : triple116 u v) : ∃ m : ℕ, 0<m ∧ P∣m ∧
      ¬(anchors116 u v f ∧ rooted116 u v f m) := by
    by_contra! H
    exact h f (H P hp (dvd_refl _)).1 (fun M hm hd => (H M hm hd).2)
  choose m hm using hh
  let N := P * ∏ f, m f
  have hn : 0<N := Nat.mul_pos hp (Finset.prod_pos (fun f _ => (hm f).1))
  obtain ⟨_,W,_,hw,hco,hd⟩ := split116 P hn
  refine ⟨W,hw,hco,?_⟩
  intro f hf ht
  have hd' : m f∣N := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem m (Finset.mem_univ f)) _
  apply (hm f).2.2
  refine ⟨hf,(testIff118 hu hv hc hne hw hco hf).mp ht _ ⟨(hm f).1,?_⟩ (hm f).2.1⟩
  intro p hp' hpm
  exact (hp'.dvd_mul.mp (hpm.trans (hd'.trans hd))).elim
    (fun e => dvd_mul_of_dvd_left (hp'.dvd_of_dvd_pow e) _) (fun e => dvd_mul_of_dvd_right e _)

theorem bounded118 {u v W : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) (hw : obstruction118 u v W) :
    let P := pool114 u v
    let b := depth117 u v (P*W)
    match113 u v ↔ boundedMatch117 u v (P^(4*b)) := by
  intro P b
  have hp : 0<P := lt_of_lt_of_le (by decide : 0<2) (poolSize114 hu hv hne).1
  have hh : 0<4*b := Nat.mul_pos (by decide) (depthSpec117
    (Nat.mul_pos hp hw.1) (show pool114 u v ∣ P*W from dvd_mul_right _ _)).2.1
  refine ⟨bounded117 hu hv hc (pow_pos hp _) (dvd_pow_self _ hh.ne')
      (pow_pos hw.1 (4*b)) (hw.2.1.pow_right _) ?_,?_⟩
  · intro f hf hr
    exact hw.2.2 f hf ((exact118 hv (pow_pos hp _) (dvd_pow_self _ hh.ne')
      (pow_pos hw.1 _) ((hw.2.1.pow_left _).pow_right _) hf).mp hr)
  rintro ⟨x,y,hx,hxy,hs,he,_⟩
  exact ⟨x,y,hx,hxy,hs,he⟩

end Stage118
