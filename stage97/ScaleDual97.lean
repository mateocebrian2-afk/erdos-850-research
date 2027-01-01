import Scale97

namespace Stage97
open Stage95 Stage96
set_option maxHeartbeats 1600000

def upperScale97 (x y : ℕ) := edge96 x * tail95 y x 1

/-- Reversing the role of the two blocks leaves the reduced multiplier
unchanged when the same endpoint correction is used. -/
theorem upperScaleEq97 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    upperScale97 x y * (y-x) = reducedStep96 x y m * block95 y := by
  have he := scaleEq96 hx hxy hm
  rw [←splitGap95 x y,scale96,mul_comm (edge96 x),mul_assoc,
      mul_left_comm (reducedStep96 x y m)] at he
  have hh := Nat.mul_left_cancel (tailPos95 hx y 1) he
  have hf : mass95 y x = mass95 x y := by
    unfold mass95
    rw [Nat.gcd_comm y x, Nat.gcd_comm (y+1), Nat.gcd_comm (y+2)]
  rw [upperScale97,←splitGap95 y x,hf,mul_comm (edge96 x),mul_assoc,hh]
  ring

def cross97 (x y : ℕ) := (x+1)^2+(x+1)*(y+1)+(y+1)^2

theorem crossEq97 {x y s u t : ℕ} (hxy : x<y)
    (he : s*(y-x)=t*block95 x) (hu : u*(y-x)=t*block95 y) :
    u+t = s+t*cross97 x y := by
  apply Nat.mul_right_cancel (Nat.sub_pos_of_lt hxy)
  rw [add_mul,hu,add_mul s,he]
  have hy : y=x+(y-x) := by omega
  generalize hd : y-x=d at *
  rw [hy]
  unfold block95 cross97
  ring

/-- A symmetric lift of the three support congruences, valid for
any common presentation sΔ=tP, uΔ=tQ. -/
theorem squareLift97 {x y s u t : ℕ} (hxy : x<y)
    (he : s*(y-x)=t*block95 x) (hu : u*(y-x)=t*block95 y) :
    (y-x)^2 ∣ (u+t-s)*(u-(s+2*t))^2 := by
  have h := crossEq97 hxy he hu
  let d := y-x
  let a := 3*(x+1)+(y-x)
  let b := x*(x+2)
  have hc : cross97 x y = 3+3*b+d*a := by
    unfold a b d cross97
    have hy : y=x+(y-x) := by omega
    generalize hd : y-x=f at *
    rw [hy]
    ring
  have h1 : u+t-s=t*(3+3*b+d*a) := by rw [h,hc,Nat.add_sub_cancel_left]
  have h2 : u-(s+2*t)=t*(3*b+d*a) := by
    rw [hc,mul_add,mul_add t 3 (3*b)] at h
    rw [mul_add]
    omega
  rw [h1,h2]
  have hf : t*b*(x+1)=s*d := by
    change _ = s*(y-x)
    rw [he]
    unfold b block95
    ring
  change d^2 ∣ _
  rw [show t*(3+3*b+d*a)*(t*(3*b+d*a))^2 =
      27*t*(t*b*(x+1))^2 + 27*t^2*(t*b*(x+1))*d*(2+3*b) +
      d^2*(t^3*(9*b*(2+3*b)+3*(1+3*b)*a^2+d*a^3)) by
        unfold a b d
        ring,hf]
  exact ⟨27*t*s^2 + 27*t^2*s*(2+3*b) + t^3*(9*b*(2+3*b)+3*(1+3*b)*a^2+d*a^3),by ring⟩

private theorem cut97 {x y s u t : ℕ} (hxy : x<y)
    (he : s*(y-x)=t*block95 x) (hu : u*(y-x)=t*block95 y) :
    s+2*t≤u := by
  have h := crossEq97 hxy he hu
  have h3 : 3≤cross97 x y := by unfold cross97; nlinarith
  have := Nat.mul_le_mul_left t h3
  omega

private theorem antiSquare {d a b : ℕ} (hd : d ∣ a+b) :
    a^2 ≡ b^2 [MOD d] := by
  have h0 := Nat.modEq_zero_iff_dvd.mpr hd
  have h1 := (h0.mul_right (2*b)).add_left (a^2)
  have h2 := (h0.pow 2).add_left (b^2)
  rw [zero_mul,add_zero,show a^2 + (a+b)*(2*b) = b^2+(a+b)^2 by ring] at h1
  rw [show (0:ℕ)^2=0 by decide,add_zero] at h2
  exact h1.symm.trans h2

/-- All denominator and numerator prime powers visible in a *square*
of the gap divide separate expressions in the opposite scale. -/
theorem dualLift97 {x y s u t D N : ℕ} (hxy : x<y)
    (he : s*(y-x)=t*block95 x) (hu : u*(y-x)=t*block95 y)
    (hd : D ∣ s) (hn : N ∣ u) :
    Nat.gcd D ((y-x)^2) ∣ (u+t)*(u-2*t)^2 ∧
    Nat.gcd N ((y-x)^2) ∣ sep97 s t * (s+2*t)^2 := by
  have h := squareLift97 hxy he hu
  have hle := cut97 hxy he hu
  let c := u+t-s
  let b := u-(s+2*t)
  change (y-x)^2 ∣ c*b^2 at h
  have hc : c+s=u+t := by unfold c; omega
  have hb : b+s=u-2*t := by unfold b; omega
  constructor
  · let d := Nat.gcd D ((y-x)^2)
    have hz : s ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr ((Nat.gcd_dvd_left _ _).trans hd)
    have hl := (hz.add_left c).mul ((hz.add_left b).pow 2)
    rw [add_zero,add_zero,hc,hb] at hl
    exact (hl.dvd_iff (dvd_refl _)).mpr ((Nat.gcd_dvd_right _ _).trans h)
  · let d := Nat.gcd N ((y-x)^2)
    have hz : d ∣ u := (Nat.gcd_dvd_left _ _).trans hn
    have hu' : d ∣ b+(s+2*t) := by rw [show b+(s+2*t)=u by unfold b; omega]; exact hz
    have hh : d ∣ c*(s+2*t)^2 :=
      ((antiSquare hu').mul_left c).dvd_iff (dvd_refl _) |>.mp ((Nat.gcd_dvd_right _ _).trans h)
    have h1 := (Nat.modEq_zero_iff_dvd.mpr hh).add_right (s*(s+2*t)^2)
    rw [←add_mul,hc,zero_add] at h1
    have h2 := ((Nat.modEq_zero_iff_dvd.mpr hz).add_right t).mul_right ((s+2*t)^2)
    rw [zero_add] at h2
    have hf := h1.symm.trans h2
    rw [←sepDvd97] at hf
    unfold sep97 at *
    rw [add_mul,Nat.sub_mul,Nat.sub_mul]
    exact hf

theorem dualScales97 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) :
    let s := scale96 x y
    let u := upperScale97 x y
    let t := reducedStep96 x y m
    Nat.gcd (tail95 x y 1) ((y-x)^2) ∣ (u+t)*(u-2*t)^2 ∧
    Nat.gcd (tail95 y x 1) ((y-x)^2) ∣ sep97 s t * (s+2*t)^2 :=
  dualLift97 hxy (scaleEq96 hx hxy hm) (upperScaleEq97 hx hxy hm)
    (dvd_mul_left _ _) (dvd_mul_left _ _)

end Stage97
