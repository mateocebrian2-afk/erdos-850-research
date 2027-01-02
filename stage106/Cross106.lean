import Positions106

/-! Any actual loss of multiplicity forces a cubic rise and a loss
that can be chosen at different positions and different primes. -/
namespace Stage106
open Stage95 Stage96 Stage98 Stage103 Stage105
set_option maxHeartbeats 1500000

theorem join106 {x y i j : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ k : ℕ, k≤2 → same98 (x+k) (y+k)) (hi : i≤2) (hj : j≤2)
    (hn : i≠j) (hadj : i=1 ∨ j=1)
    (hr : ¬ y+i∣(x+i)^3) (hd : ¬ x+j∣y+j) : mixed106 x y := by
  obtain ⟨p,hp⟩ := up106 hx hxy hs hi hr
  obtain ⟨q,hq⟩ := down106 hx hxy hd
  refine ⟨i,j,p,q,hi,hj,hn,?_,hp,hq⟩
  rintro rfl
  have := shared106 hi hj hn hp.1 hp.2.1 hq.2.1
  omega

theorem bothDrop106 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ k : ℕ, k≤2 → same98 (x+k) (y+k)) (hc : x+1∣y+1)
    (h0 : ¬x∣y) (h2 : ¬x+2∣y+2) : mixed106 x y := by
  obtain ⟨hl,hr⟩ := sides106 hx hxy hs hc
  obtain ⟨p,hp⟩ := up106 (i:=0) hx hxy hs (by decide) hl
  obtain ⟨q,hq⟩ := down106 (i:=2) hx hxy h2
  by_cases hn : p=q
  swap
  · exact ⟨0,2,p,q,by decide,by decide,by decide,hn,hp,hq⟩
  subst q
  obtain ⟨r,hu⟩ := up106 (i:=2) hx hxy hs (by decide) hr
  obtain ⟨s,hv⟩ := down106 (i:=0) hx hxy h0
  refine ⟨2,0,r,s,by decide,by decide,by decide,?_,hu,hv⟩
  rintro rfl
  have he := (shared106 (by decide : 0≤2) (by decide : 2≤2) (by decide) hp.1 hp.2.1 hq.2.1).1
  have hf := (shared106 (by decide : 2≤2) (by decide : 0≤2) (by decide) hu.1 hu.2.1 hv.2.1).1
  subst p
  subst r
  have := hp.2.2
  have := hv.2.2
  omega

theorem cross106 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : ¬monotone106 x y) :
    mixed106 x y := by
  have hends (hc : x+1∣y+1) : ¬x∣y ∨ ¬x+2∣y+2 := by
    by_contra! h
    apply hd
    intro i hi
    interval_cases i
    · exact h.1
    · exact hc
    exact h.2
  by_cases hc : x+1∣y+1
  · by_cases hm : y+1∣(x+1)^3
    · have h4 := hm.trans (pow_dvd_pow _ (by decide : 3≤4))
      exact bothDrop106 hx hxy hs hc
        (fun h => endpointCenterFour105 hx hxy hs (Or.inl rfl) h hc h4)
        (fun h => endpointCenterFour105 hx hxy hs (Or.inr rfl) h hc h4)
    rcases hends hc with h|h
    · exact join106 (i:=1) (j:=0) hx hxy hs (by decide) (by decide) (by decide) (by decide) hm h
    exact join106 (i:=1) (j:=2) hx hxy hs (by decide) (by decide) (by decide) (by decide) hm h
  by_cases hl : y∣x^3
  swap
  · exact join106 (i:=0) (j:=1) hx hxy hs (by decide) (by decide) (by decide) (by decide) hl hc
  by_cases hr : y+2∣(x+2)^3
  swap
  · exact join106 (i:=2) (j:=1) hx hxy hs (by decide) (by decide) (by decide) (by decide) hr hc
  have hm : ¬y+1∣(x+1)^3 := by
    intro h
    apply noCube103 hx hxy
    intro i hi
    interval_cases i
    · exact hl
    · exact h
    exact hr
  by_cases h0 : x∣y
  · exact join106 (i:=1) (j:=2) hx hxy hs (by decide) (by decide) (by decide) (by decide) hm
      (fun h2 => leftEdges106 hx hxy hs h0 h2 hl)
  exact join106 (i:=1) (j:=0) hx hxy hs (by decide) (by decide) (by decide) (by decide) hm h0

theorem mixedIff106 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) :
    mixed106 x y ↔ ¬monotone106 x y := by
  refine ⟨?_,cross106 hx hxy hs⟩
  rintro ⟨i,j,p,q,_,hj,_,_,_,_,_,hv⟩ hd
  exact hv.not_ge (((Nat.factorization_le_iff_dvd (by omega : x+j≠0) (by omega : y+j≠0)).mpr
    (hd j hj)) q)
end Stage106
