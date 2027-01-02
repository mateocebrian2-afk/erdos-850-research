import GapVal111
import Base109

/-! Exact 3-adic test at a single endpoint. -/
namespace Stage111
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110
set_option maxHeartbeats 2400000

theorem exactVal111 {X A B t w k z q a Y r j : ℕ}
    (ha : 1<A) (hw : 0<w) (hx : X=3^w*z) (hz : ¬3∣z) (ht : ¬3∣t)
    (he : 2*A=2+t*X*(X+1)) (hb : 2*B+t=t*X^2+2) (hq : A=q^a)
    (hy : t*Y^2+2 ≡ t [MOD 3^(2*w+k)])
    (hj : 2*q^j ≡ t+t*Y [MOD 3^(w+k)])
    (hs : X+Y=3^w*r) (hr : ¬3∣r)
    (ha' : a<3^k) (hj' : j<3^k) :
    3^(2*w+k)∣B ↔ j=a := by
  constructor
  · intro hd
    by_contra hn
    exact boundVal111 ha hw hx hz ht he hb hq hy hj hs hr hn ha' hj' hd
  rintro rfl
  rw [←hq,he] at hj
  have hc := hy.of_dvd (pow_dvd_pow 3 (by omega : w+k≤2*w+k))
  have hp := hj.trans (hc.symm.add_right (t*Y))
  rw [show t*Y^2+2+t*Y=2+t*Y*(Y+1) by ring] at hp
  have hh := Nat.ModEq.add_left_cancel' 2 hp
  rw [mul_assoc,mul_assoc t Y] at hh
  have hxy := Nat.ModEq.cancel_left_of_coprime
    (show Nat.gcd (3^(w+k)) t = 1 from
      (Nat.prime_three.coprime_iff_not_dvd.mpr ht).pow_left _) hh
  have hu : ¬3∣X+Y+1 := by
    have hh' : 3∣X+Y := by rw [hs];exact dvd_mul_of_dvd_left (dvd_pow_self _ hw.ne') _
    omega
  have hm : X ≡ Y [MOD 3^(w+k)] := by
    apply Nat.ModEq.cancel_left_of_coprime
      (show Nat.gcd (3^(w+k)) (X+Y+1) = 1 from
        (Nat.prime_three.coprime_iff_not_dvd.mpr hu).pow_left _)
    rw [show (X+Y+1)*X=X*(X+1)+X*Y by ring,show (X+Y+1)*Y=Y*(Y+1)+X*Y by ring]
    exact hxy.add_right _
  have hn := (hm.mul_left r).mul_left' (3^w)
  rw [←mul_assoc,←mul_assoc (3^w) r Y,←hs,←pow_add,show w+(w+k)=2*w+k by omega,
    show (X+Y)*X=X^2+X*Y by ring,show (X+Y)*Y=Y^2+X*Y by ring] at hn
  have hh' := (((Nat.ModEq.add_right_cancel' (X*Y) hn).mul_left t).add_right 2).trans hy
  rw [←hb] at hh'
  have hd : 2*B ≡ 0 [MOD 3^(2*w+k)] :=
    Nat.ModEq.add_right_cancel' t (by rwa [zero_add])
  exact ((Nat.prime_three.coprime_iff_not_dvd.mpr (by decide : ¬3∣2)).pow_left _).dvd_of_dvd_mul_left
    (Nat.modEq_zero_iff_dvd.mp hd)

end Stage111
