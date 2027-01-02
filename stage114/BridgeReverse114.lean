import LargeReverse114

/-! Recover the exact relation between the two outer numerators and Q. -/
namespace Stage114
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113
set_option maxHeartbeats 2000000

theorem bridgeReverse114 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {g d n H L Q : ℕ} (hg : 0<g) (hd : 0<d) (hH : 0<H) (hcn : d.Coprime n)
    (ex : x+1=d*g) (ey : y+1=n*g) (ev : v=d*L)
    (eX : x*(x+2)=L*H) (eY : y*(y+2)=Q*H) :
    let N := num112 x y 0 * num112 x y 2
    n=num112 x y 1 ∧ d=den112 x y 1 ∧ (Q=N ∨ Q=2*N) := by
  intro N
  obtain ⟨hd0,_,_,_,_,_,e0,_⟩ := row112 hx hxy hs hu hv hc he (i:=0) (by decide)
  obtain ⟨_,_,hcn1,_,_,_,e1,_⟩ := row112 hx hxy hs hu hv hc he (i:=1) (by decide)
  obtain ⟨hd2,_,_,_,_,_,e2,_⟩ := row112 hx hxy hs hu hv hc he (i:=2) (by decide)
  have he1 : d*num112 x y 1=n*den112 x y 1 := by
    apply Nat.mul_right_cancel hg
    rw [mul_right_comm d,mul_right_comm n,←ex,←ey,e1]
  have hdd : d=den112 x y 1 := by
    apply Nat.dvd_antisymm
    · exact hcn.dvd_of_dvd_mul_left (show d∣n*den112 x y 1 by rw [←he1];exact dvd_mul_right _ _)
    exact hcn1.dvd_of_dvd_mul_right (show den112 x y 1∣d*num112 x y 1 by rw [he1];exact dvd_mul_left _ _)
  have hnn : n=num112 x y 1 := by
    apply Nat.mul_left_cancel hd
    rw [he1,←hdd,mul_comm]
  refine ⟨hnn,hdd,?_⟩
  let R := den112 x y 0 * den112 x y 2
  have hp : 0<R := Nat.mul_pos hd0 hd2
  have hz : L*N=Q*R := by
    apply Nat.mul_right_cancel hH
    rw [mul_right_comm L,mul_right_comm Q,←eX,←eY]
    unfold N R
    simp only [Nat.add_zero] at e0
    rw [mul_mul_mul_comm,e0,e2,mul_mul_mul_comm]
  have heL : L=R ∨ L=2*R := by
    rcases denom112 hx hxy hs hu hv hc he with h|h
    · left
      apply Nat.mul_left_cancel hd
      rw [←ev,h,hdd]
      unfold R
      ring
    right
    apply Nat.mul_left_cancel hd
    rw [←ev,h,hdd]
    unfold R
    ring
  rcases heL with h|h
  · left
    apply Nat.mul_right_cancel hp
    rw [←hz,h,mul_comm]
  right
  apply Nat.mul_right_cancel hp
  rw [←hz,h]
  ring

end Stage114
