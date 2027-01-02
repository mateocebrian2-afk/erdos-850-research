import Global111

/-! Simultaneous compression of the three positions at a reduced rational step. -/
namespace Stage112
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111
set_option maxHeartbeats 2300000

theorem modelAlt112 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    ∃ g d n H L Q : ℕ, 0<g ∧ 0<d ∧ d<n ∧ 0<H ∧ 0<L ∧ 0<Q ∧
      d.Coprime n ∧ d.Coprime L ∧ H.Coprime g ∧
      x+1=d*g ∧ y+1=n*g ∧ n=d+u*H ∧ v=d*L ∧ x*(x+2)=L*H ∧
      y*(y+2)=Q*H ∧ Q=L+u*(n+d)*g^2 ∧
      d^2*Q=L*n^2+u*(n+d) ∧ u*d^2*g^2+v=L*n+u := by
  let g := (x+1).gcd (y+1)
  let d := (x+1)/g
  let n := (y+1)/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have ex : x+1=d*g := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  have ey : y+1=n*g := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
  have hd : 0<d := Nat.pos_of_mul_pos_right (b:=g) (by omega)
  have hdn : d<n := Nat.lt_of_mul_lt_mul_right (show d*g<n*g by omega)
  have hcn : d.Coprime n := Nat.coprime_div_gcd_div_gcd hg
  have he' : v*n=d*(u*(x*(x+2))+v) := by
    have hh := congrArg (v * ·) (show y-x+(x+1)=y+1 by omega)
    dsimp only at hh
    rw [mul_add,he,ey] at hh
    unfold block95 at hh
    rw [ex] at hh
    apply Nat.mul_right_cancel hg
    linarith only [hh]
  obtain ⟨L,hL⟩ := hcn.dvd_of_dvd_mul_right (show d∣v*n by rw [he'];exact dvd_mul_right _ _)
  have hl : 0<L := Nat.pos_of_mul_pos_left (a:=d) (by omega)
  have he'' : L*n=u*(x*(x+2))+L*d := by
    rw [hL,mul_assoc] at he'
    rw [mul_comm L d]
    exact Nat.mul_left_cancel hd he'
  have huL := Nat.Coprime.of_dvd_right (show L∣v from ⟨d,by rw [hL,mul_comm]⟩) hc
  obtain ⟨H,hH⟩ := huL.symm.dvd_of_dvd_mul_left
    (show L∣u*(x*(x+2)) by rw [←Nat.dvd_add_left (dvd_mul_right L d),←he'']; exact dvd_mul_right _ _)
  have hH0 : 0<H := Nat.pos_of_mul_pos_left (a:=L) (by rw [←hH];positivity)
  have hn : n=d+u*H := by
    apply Nat.mul_left_cancel hl
    linarith only [he'',congrArg (u * ·) hH]
  have hsq : L*H+1=d^2*g^2 := by rw [←hH,←mul_pow,←ex];ring
  have hcop : (L*H).Coprime (d*g) := by
    apply Nat.coprime_of_dvd
    intro p hp hpl hpd
    apply hp.not_dvd_one
    have hh : p∣L*H+1 := by rw [hsq,←mul_pow];exact dvd_pow hpd (by decide)
    exact (Nat.dvd_add_right hpl).mp hh
  have hcL : d.Coprime L := Nat.Coprime.of_dvd_left (dvd_mul_right _ _)
    (Nat.Coprime.of_dvd_right (dvd_mul_right _ _) hcop.symm)
  have hcG : H.Coprime g := Nat.Coprime.of_dvd_left (dvd_mul_left _ _)
    (Nat.Coprime.of_dvd_right (dvd_mul_left _ _) hcop)
  let Q := L+u*(n+d)*g^2
  refine ⟨g,d,n,H,L,Q,hg,hd,hdn,hH0,hl,by unfold Q;positivity,hcn,hcL,hcG,
    ex,ey,hn,hL,hH,?_,rfl,?_,?_⟩
  · have hs : y*(y+2)+1=n^2*g^2 := by rw [←mul_pow,←ey];ring
    unfold Q
    rw [hn] at hs ⊢
    linarith only [hs,hsq]
  · unfold Q
    rw [hn]
    linarith only [congrArg (fun z : ℕ => u*(d+u*H+d)*z) hsq]
  rw [hL,hn]
  linarith only [congrArg (u * ·) hsq]

end Stage112
