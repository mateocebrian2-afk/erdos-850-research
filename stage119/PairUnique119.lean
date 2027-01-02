import FactUnique119

namespace Stage119
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Stage118
set_option maxHeartbeats 2600000

private theorem roots {R : Type*} [CommRing R] [IsDomain R]
    (x y b u v : R) (h2 : (2:R)≠0)
    (h : x+y=2*b+2*u) (g : x^2+y^2+4*u*v=2*x*y+4*u*(b+u)) :
    x*y=b^2+u*b+u*v := by
  apply mul_left_cancel₀ (mul_ne_zero h2 h2)
  linear_combination (x+y+2*b+2*u)*h - g

theorem pairUnique119 {u v p : ℕ} (X Y : FamilyUnique119 u v)
    (hp : p.Prime) (ho : ¬p∣2)
    (he : valUnique119 X p 1 ≡ valUnique119 Y p 1 [MOD p]) :
    valUnique119 X p 0 * valUnique119 X p 2 ≡
      valUnique119 Y p 0 * valUnique119 Y p 2 [MOD p] ∧
    ((valUnique119 X p 0 ≡ valUnique119 Y p 0 [MOD p] ∧
      valUnique119 X p 2 ≡ valUnique119 Y p 2 [MOD p]) ∨
     (valUnique119 X p 0 ≡ valUnique119 Y p 2 [MOD p] ∧
      valUnique119 X p 2 ≡ valUnique119 Y p 0 [MOD p])) := by
  letI : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p)≠0 := by
    intro h
    apply ho
    apply Nat.modEq_zero_iff_dvd.mp
    rw [←ZMod.natCast_eq_natCast_iff]
    simpa using h
  have hs (T : FamilyUnique119 u v) : curveProfile118 u v p (valUnique119 T p) := T.curve p hp
  obtain ⟨hx,hx'⟩ := hs X
  obtain ⟨hy,hy'⟩ := hs Y
  rw [←ZMod.natCast_eq_natCast_iff] at hx hx' hy hy' he
  push_cast at hx hx' hy hy'
  rw [he] at hx hx'
  have hprod := (roots _ _ _ _ _ h2 hx hx').trans (roots _ _ _ _ _ h2 hy hy').symm
  have hsum := hx.trans hy.symm
  simp only [←ZMod.natCast_eq_natCast_iff,Nat.cast_mul]
  refine ⟨hprod,?_⟩
  have hpoly :
      ((valUnique119 X p 0 : ZMod p)-valUnique119 Y p 0) *
        (valUnique119 X p 0-valUnique119 Y p 2) = 0 := by
    linear_combination (valUnique119 X p 0 : ZMod p)*hsum - hprod
  rcases mul_eq_zero.mp hpoly with h|h
  · have hh := sub_eq_zero.mp h
    rw [hh] at hsum
    exact Or.inl ⟨hh,add_left_cancel hsum⟩
  have hh := sub_eq_zero.mp h
  rw [hh,add_comm (valUnique119 Y p 0 : ZMod p)] at hsum
  exact Or.inr ⟨hh,add_left_cancel hsum⟩

end Stage119
