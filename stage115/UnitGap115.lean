import MainGap115

/-! If the endpoint denominators are simultaneously units modulo
the product of the endpoint numerators, the order is the full index. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 2300000

theorem unitGap115 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    (hunit : (den112 x y 0*den112 x y 2).Coprime (num112 x y 0*num112 x y 2)) :
    let n := num112 x y 1
    let d := den112 x y 1
    let N := num112 x y 0*num112 x y 2
    let R := restGap115 N (n-d)
    18*u^2<R ∧ (∀ f : ℕ, n^f ≡ d^f [MOD N] ↔ R∣f) := by
  intro n d N R
  obtain ⟨k,g,H,_,hper,_,hex,ex,ey,_,_,h18,_⟩ := mainGap115 hx hxy hs hu hv hc he
  refine ⟨h18,?_⟩
  suffices hh : k=R by rwa [←hh]
  apply hex
  rcases Nat.even_or_odd N with h|h
  · right
    have h2 := even_iff_two_dvd.mp h
    obtain ⟨_,_,_,_,h0,_,hx0,_⟩ := row112 hx hxy hs hu hv hc he (i:=0) (by decide)
    obtain ⟨_,_,_,_,h2',_,hx2,_⟩ := row112 hx hxy hs hu hv hc he (i:=2) (by decide)
    have hy : 2∣y := by
      rcases Nat.prime_two.dvd_mul.mp h2 with h|h
      · exact h.trans h0
      have := h.trans h2'
      omega
    have he2 := (hs 0 (by decide) 2 Nat.prime_two).mpr hy
    have hcd := hunit.of_dvd_right h2
    have hx4 : 4∣y-x := by
      rcases (show 4∣x ∨ 4∣x+2 by omega) with ht|ht
      · have hb := dvd_mul_of_dvd_left ht (num112 x y 0)
        simp only [Nat.add_zero] at hx0
        rw [hx0] at hb
        have h0' : 4∣y := ((hcd.of_dvd_left (dvd_mul_right _ _)).symm.pow_left 2).dvd_of_dvd_mul_right hb
        exact Nat.dvd_sub h0' ht
      have hb := dvd_mul_of_dvd_left ht (num112 x y 2)
      rw [hx2] at hb
      have h2'' : 4∣y+2 := ((hcd.of_dvd_left (dvd_mul_left _ _)).symm.pow_left 2).dvd_of_dvd_mul_right hb
      omega
    have hg : ¬2∣g := fun h => by
      have ht := dvd_mul_of_dvd_right h (den112 x y 1)
      rw [←ex] at ht
      omega
    apply ((Nat.prime_two.coprime_iff_not_dvd.mpr hg).pow_left 2).dvd_of_dvd_mul_right
    rw [Nat.sub_mul,←ex,←ey]
    simpa using hx4
  exact Or.inl h

end Stage115
