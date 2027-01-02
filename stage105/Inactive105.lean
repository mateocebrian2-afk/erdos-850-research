import Three104

/-! Any part of the gap coprime to the upward changes constrains the
upper excesses, including neutral primes and the whole multiplicity
in the gap of any such prime. -/
namespace Stage105
open Stage95 Stage96 Stage97 Stage98
set_option maxHeartbeats 1300000

theorem inactiveDiv105 {x y m A : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (ha : A∣y-x) (hc : A.Coprime (tail95 y x 1))
    (k : ℕ) :
    A^k * reducedStep96 x y m * block95 y ∣ edge96 x * tail95 y x (k+1) * (y-x)^(k+1) := by
  let t := reducedStep96 x y m
  let N := tail95 y x 1
  let S := tail95 y x (k+1)
  let g := Nat.gcd N ((y-x)^k)
  have hh : A^k * g ∣ (y-x)^k :=
    (Nat.Coprime.of_dvd_right (Nat.gcd_dvd_left _ _) (hc.pow_left k)).mul_dvd_of_dvd_of_dvd
      (pow_dvd_pow_of_dvd ha k) (Nat.gcd_dvd_right _ _)
  have he : 2∣y-x := by
    have := upperRadMod96 (hx.trans hxy)
    rw [hm]
    exact dvd_mul_of_dvd_right (by omega : 2∣upperRad95 y) _
  have hn : S*g=N := collapse95 (δ:=y-x) (hx.trans hxy) hx (Or.inr (by omega)) (by omega) k
  have hu : edge96 x*N*(y-x)=t*block95 y := upperScaleEq97 hx hxy hm
  have hf : A^k * t * block95 y = (edge96 x*S*(y-x))*(A^k*g) := by
    rw [mul_assoc,←hu,←hn]
    ring
  rw [hf,show edge96 x * tail95 y x (k+1) * (y-x)^(k+1) =
    (edge96 x*S*(y-x))*(y-x)^k by unfold S; ring]
  exact mul_dvd_mul (dvd_refl _) hh

theorem inactive105 {x y m A : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (ha : A∣y-x) (hc : A.Coprime (tail95 y x 1)) :
    A^2 * reducedStep96 x y m < edge96 x * tail95 y x 3 := by
  have he : 0<edge96 x := Nat.gcd_pos_of_pos_left _ hx
  have hs : 0<tail95 y x 3 := tailPos95 (by omega) _ _
  have hd : 0<y-x := by omega
  have h := Nat.le_of_dvd (by positivity : 0<edge96 x * tail95 y x 3 * (y-x)^3)
    (inactiveDiv105 hx hxy hm ha hc 2)
  have hb : (y-x)^3 < block95 y := by
    have hu := Nat.pow_lt_pow_left (by omega : y-x<y) (by decide : 3≠0)
    unfold block95
    nlinarith
  apply Nat.lt_of_mul_lt_mul_right (a:=block95 y)
  exact h.trans_lt (Nat.mul_lt_mul_of_pos_left hb (by positivity))


private theorem tailGcdAux105 {a b δ e t : ℕ} (ha : 0<a) (hb : 0<b)
    (he : e*δ=t*mass95 a b) (hc : t.Coprime (tail95 a b 1))
    (h : a+δ=b ∨ b+δ=a) (hp : 2∣a ↔ 2∣b) (k : ℕ) :
    tail95 a b (k+1) = block95 a / Nat.gcd (block95 a) (e*δ^(k+1)) := by
  let G := mass95 a b
  let N := tail95 a b 1
  have hh : block95 a=G*N := (splitGap95 a b).symm.trans (mul_comm _ _)
  have hg : Nat.gcd (block95 a) (e*δ^(k+1)) = G*Nat.gcd N (δ^k) := by
    rw [hh,pow_succ',←mul_assoc e,he,show t*mass95 a b*δ^k=G*(t*δ^k) by unfold G; ring,
      Nat.gcd_mul_left, hc.gcd_mul_left_cancel_right]
  have hv : 0<N := tailPos95 ha _ _
  have ht : 0<G := Nat.pos_of_mul_pos_right (b:=N) (by rw [←hh]; unfold block95; positivity)
  have hk : 0<N.gcd (δ^k) := Nat.gcd_pos_of_pos_left _ hv
  rw [hg,hh]
  symm
  apply Nat.div_eq_of_eq_mul_left (Nat.mul_pos ht hk)
  apply Eq.trans (congrArg (G*·) (show N = _ from (collapse95 ha hb h hp k).symm))
  ring

/-- All upward and downward excess products can also be recovered
by a single gcd on the cubic block values, including the shared 2. -/
theorem tailGcd105 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (k : ℕ) :
    let W := edge96 x * (y-x)^(k+1)
    tail95 x y (k+1) = block95 x / Nat.gcd (block95 x) W ∧
    tail95 y x (k+1) = block95 y / Nat.gcd (block95 y) W := by
  let t := reducedStep96 x y m
  have he : 2∣y-x := by
    have := upperRadMod96 (hx.trans hxy)
    rw [hm]
    exact dvd_mul_of_dvd_right (by omega : 2∣upperRad95 y) _
  have hs : edge96 x*(y-x)=t*mass95 x y := by
    apply Nat.mul_left_cancel (tailPos95 hx y 1)
    calc
      _ = scale96 x y*(y-x) := by unfold scale96; ring
      _ = t * block95 x := scaleEq96 hx hxy hm
      _ = _ := by rw [←splitGap95 x y]; ring
  have ht : t.Coprime (tail95 y x 1) :=
    (Nat.Coprime.of_dvd_left (dvd_mul_left _ _) (commonCoprime97 hx hxy hm)).symm
  have hf : mass95 x y=mass95 y x := by
    unfold mass95
    rw [Nat.gcd_comm y x, Nat.gcd_comm (y+1), Nat.gcd_comm (y+2)]
  refine ⟨tailGcdAux105 hx (hx.trans hxy) hs (reducedCoprime97 hx hxy hm).symm
      (Or.inl (by omega)) (by omega) k,?_⟩
  rw [hf] at hs
  exact tailGcdAux105 (hx.trans hxy) hx hs ht (Or.inr (by omega)) (by omega) k
end Stage105
