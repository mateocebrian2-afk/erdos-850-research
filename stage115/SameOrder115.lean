import ExactOrder115

/-! A common multiplicative subgroup cannot distinguish the two
complementary ratios at a single joint modulus. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 1300000

theorem sameOrder115 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {i j k m : ℕ} [NeZero m] (hi : i≤2) (hj : j≤2) (hk : k≤2)
    (hij : i≠j) (hik : i≠k) (hm : m∣num112 x y i)
    (hj' : goodOrder115 m x y j) (hk' : goodOrder115 m x y k)
    {z w : (ZMod m)ˣ} (hz : unitOrder115 z (num112 x y j) (den112 x y j))
    (hw : unitOrder115 w (num112 x y k) (den112 x y k)) :
    let g := m.gcd (y-x)
    (∃ e : ℕ, e<m/g ∧ e.Coprime (m/g) ∧ z^e=w) ∧
    ∀ V : Subgroup (ZMod m)ˣ, (z∈V ↔ w∈V) ∧ (z∈V ↔ z∈V ∧ w∈V ∧ z*w∈V) := by
  intro g
  obtain ⟨hz',hoz,hsz⟩ := (exactOrder115 hx hxy hs hu hv hc he hi hj hij hm hj').2 z hz
  obtain ⟨hw',how,hsw⟩ := (exactOrder115 hx hxy hs hu hv hc he hi hk hik hm hk').2 w hw
  obtain ⟨e,he1,he2⟩ := (hsz w).mp hw'
  obtain ⟨d,_,hd⟩ := (hsw z).mp hz'
  change e<m/g at he1
  have hc' : e.Coprime (m/g) := by
    have hh : m/g∣e*(m/g/(m/g).gcd e) := by
      rw [mul_comm e]
      exact (periodOrder115 (Nat.pos_of_ne_zero (show m/g≠0 by omega)) _).mpr (dvd_refl _)
    have ht := (how _).mp (by rw [←he2,←pow_mul];exact (hoz _).mpr hh :
      w^(m/g/(m/g).gcd e)=1)
    change m/g ∣ m/g/(m/g).gcd e at ht
    have hpos : 0<m/g := by omega
    have hg : 0<(m/g).gcd e := Nat.gcd_pos_of_pos_left _ hpos
    have hh' := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _)) hg) ht
    have hn : (m/g).gcd e<2 := by
      by_contra! h
      have hh'' := Nat.mul_le_mul hh' h
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at hh''
      omega
    exact Nat.Coprime.symm (show Nat.Coprime (m/g) e from Nat.coprime_iff_gcd_eq_one.mpr (by omega))
  refine ⟨⟨e,he1,hc',he2⟩,fun V => ?_⟩
  have h1 : z∈V → w∈V := fun h => he2 ▸ V.pow_mem h e
  have h2 : w∈V → z∈V := fun h => hd ▸ V.pow_mem h d
  exact ⟨⟨h1,h2⟩,⟨fun h => ⟨h,h1 h,V.mul_mem h (h1 h)⟩,fun h => h.1⟩⟩

end Stage115
