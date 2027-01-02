import Anchors116

namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

theorem fixed116 {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hno : ¬match113 u v)
    (H : ∀ M : ℕ, 0<M → pool114 u v∣M → ∃ z : ℕ, layer114 u v M z) :
    ∃ f : triple116 u v, anchors116 u v f ∧
      ∀ M : ℕ, 0<M → pool114 u v∣M → rooted116 u v f M := by
  classical
  let P := pool114 u v
  have hp0 : 0<P := lt_of_lt_of_le (by decide : 0<2) (poolSize114 hu hv hne).1
  by_contra hn
  have hbad (f : triple116 u v) : ∃ m : ℕ, 0<m ∧ P∣m ∧
      ¬(anchors116 u v f ∧ rooted116 u v f m) := by
    by_contra! h
    exact hn ⟨f,(h P hp0 (dvd_refl _)).1,fun M hm hd => (h M hm hd).2⟩
  choose m hm using hbad
  let M := P * ∏ f, m f
  have hM : 0<M := Nat.mul_pos hp0 (Finset.prod_pos (fun f _ => (hm f).1))
  have hd : P∣M := dvd_mul_right _ _
  let k := precision116 u v M+2
  have hN := Nat.mul_pos (pow_pos hp0 k) hM
  have hmn : M∣P^k*M := dvd_mul_left _ _
  obtain ⟨z,hz⟩ := H _ hN (hd.trans hmn)
  rcases branch116 hu hv hc hne hp0 (dvd_refl _) hM hN (le_refl k)
      (dvd_mul_right _ _) hmn hz with ht|ht
  · obtain ⟨_,_,hx⟩ := ht
    exact hno (recover114 hu hv hc hne hx)
  obtain ⟨f,hf,hr⟩ := anchorsAt116 hM hd (down116 hM hd hmn hN hz) ht
  have hfm : m f∣M := dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem m (Finset.mem_univ f)) _
  exact (hm f).2.2 ⟨hf,rootedDown116 (hm f).1 (hm f).2.1 hM hfm hr⟩

end Stage116
