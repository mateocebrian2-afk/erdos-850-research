import LiftOuter112

/-! Simultaneous endpoint condition for every central choice of prime. -/
namespace Stage112
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111
set_option maxHeartbeats 2400000

theorem pairOuter112 {x y u v k : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hv : 0<v)
    (he : v*(y-x)=u*block95 x) (hsize : k≤5 ∨ 3^k*(x+2)<y) :
    ∃ p r : ℕ, rise106 x y 0 p 1 ∧ rise106 x y 2 r 1 ∧ p≠r ∧
      p*r∣2*u+v ∧ (p=3 ∨ r=3 → 9∣2*u+v ∧
        ∃ z : ℕ, z^2+4*u*v ≡ u^2 [MOD 3^(k+1)]) ∧
      ∀ q : ℕ, q.Prime → q∣x+1 → p≠q ∧ r≠q := by
  let l := max k 5
  have hsize' : l≤5 ∨ 3^l*(x+2)<y := by
    unfold l
    by_cases h : k≤5
    · exact Or.inl (by omega)
    rw [max_eq_left (by omega : 5≤k)]
    exact hsize
  obtain ⟨p,hp,h3p⟩ := liftOuter112 hx hxy hs (Or.inl rfl : 0=0 ∨ 0=2) hsize'
  obtain ⟨r,hr,h3r⟩ := liftOuter112 hx hxy hs (Or.inr rfl : 2=0 ∨ 2=2) hsize'
  have hl : 1≤l := by unfold l;omega
  have hk : k≤l := le_max_left _ _
  obtain ⟨hpe,hpe3⟩ := edgeOuter112 hx hxy hv he (Or.inl rfl) hp
    (fun h => by have := h3p h;omega)
  obtain ⟨hre,hre3⟩ := edgeOuter112 hx hxy hv he (Or.inr rfl) hr
    (fun h => by have := h3r h;omega)
  have hpr := risesSeparate106 hx hxy (by decide) (by decide) (by decide)
    (by decide) (by decide) hp hr
  refine ⟨p,r,hp,hr,hpr,((Nat.coprime_primes hp.1 hr.1).mpr hpr).mul_dvd_of_dvd_of_dvd hpe hre,
    ?_,?_⟩
  · intro h
    refine ⟨h.elim hpe3 hre3,?_⟩
    rcases h with rfl|rfl
    · exact squareOuter112 hx hxy hv he (i:=0) (Or.inl rfl) (by have := h3p rfl;omega)
    exact squareOuter112 hx hxy hv he (i:=2) (Or.inr rfl) (by have := h3r rfl;omega)
  intro s hsp hsd
  constructor
  · rintro rfl
    exact (shared106 (by decide : 0≤2) (by decide : 1≤2) (by decide) hsp hp.2.1 hsd).2.elim
      (by omega) (by omega)
  rintro rfl
  exact (shared106 (by decide : 2≤2) (by decide : 1≤2) (by decide) hsp hr.2.1 hsd).2.elim
    (by omega) (by omega)

end Stage112
