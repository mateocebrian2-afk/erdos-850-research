import Side104
import Geom104
import Three104

/-! Side loss and geometric bounds, retaining the shared factor of two. -/
namespace Stage104
open Stage95 Stage96 Stage97 Stage98 Stage103
set_option maxHeartbeats 1500000

private theorem joinSide104 {H T K C : ℕ} (hc : 0<C) (hk : 0<K) (h1 : H∣K)
    (h2 : T∣K) (hg : H.gcd T∣C) : H*T ≤ C*K := by
  rw [←Nat.gcd_mul_lcm]
  exact Nat.mul_le_mul (Nat.le_of_dvd hc hg) (Nat.le_of_dvd hk (Nat.lcm_dvd h1 h2))

private theorem sidePow104 {a b : ℕ} (k : ℕ) (h : a.gcd b ∣ 2) :
    (a^k).gcd b ∣ 2^k := by
  rw [Nat.gcd_comm]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact (Nat.gcd_mul_right_dvd_mul_gcd _ _ _).trans (mul_dvd_mul ih (by rwa [Nat.gcd_comm]))

private theorem partDvdSide104 (a b : ℕ) : part95 a b 1 ∣ a :=
  ⟨_,(reduce98 a b).1.symm.trans (mul_comm _ _)⟩

private theorem capSide104 {x y i : ℕ} (hx : 0<x) (hxy : x<y)
    (hi : i=0 ∨ i=2)
    (hd : x+i∣(y+i)^2) :
    let d := part95 (x+i) (y+i) 1
    d∣y-x ∧ d.gcd (tail95 y x 1) ∣ 2 := by
  let d := part95 (x+i) (y+i) 1
  have hh : d∣y-x := by
    have hu := localCollapse95 (x:=x+i) (y:=y+i) (δ:=y-x) (by omega) (by omega)
      (Or.inl (by omega)) 1
    have hm : part95 (x+i) (y+i) 2=1 := by
      rw [part95,Nat.gcd_eq_left hd,Nat.div_self (by omega)]
    rw [hm,one_mul,pow_one] at hu
    exact (dvd_of_eq hu.symm).trans (Nat.gcd_dvd_right _ _)
  have he : d∣y+i := by
    rw [show y+i=x+i+(y-x) by omega]
    exact dvd_add (partDvdSide104 _ _) hh
  have hc : d.Coprime (part95 (y+i) (x+i) 1) := (reducedPos98 (by omega) (by omega)).2.2
  have h1 : d.Coprime (part95 (y+1) (x+1) 1) := by
    apply Nat.Coprime.of_dvd he (partDvdSide104 _ _)
    rcases hi with h|h
    · rw [h,add_zero]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    rw [h]
    exact Nat.Coprime.symm (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (y+1)))
  refine ⟨hh,?_⟩
  change d.gcd (tail95 y x 1) ∣ 2
  unfold tail95
  rw [mul_comm (part95 y x 1),mul_assoc,h1.symm.gcd_mul_left_cancel_right]
  rcases hi with h|h
  · rw [h,add_zero,add_zero] at hc
    rw [h,add_zero] at he
    rw [hc.symm.gcd_mul_left_cancel_right]
    exact (Nat.dvd_add_right ((Nat.gcd_dvd_left _ _).trans he)).mp
      ((Nat.gcd_dvd_right _ _).trans (partDvdSide104 _ _))
  rw [h] at hc he
  rw [mul_comm (part95 y x 1),hc.symm.gcd_mul_left_cancel_right]
  exact (Nat.dvd_add_right ((Nat.gcd_dvd_right _ _).trans (partDvdSide104 _ _))).mp
      ((Nat.gcd_dvd_left _ _).trans he)


theorem sideCost104 {x y m i : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hi : i=0 ∨ i=2)
    (hd : x+i∣(y+i)^2) :
    (part95 (x+i) (y+i) 1)^2 < 8*tail95 y x 3 := by
  let d := part95 (x+i) (y+i) 1
  let N := tail95 y x 1
  let S := tail95 y x 3
  let G := Nat.gcd N ((y-x)^2)
  have he : 2∣y-x := by
    have := upperRadMod96 (hx.trans hxy)
    rw [hm]
    exact dvd_mul_of_dvd_right (by omega : 2∣upperRad95 y) _
  have hn : S*G=N := collapse95 (δ:=y-x) (hx.trans hxy) hx (Or.inr (by omega)) (by omega) 2
  obtain ⟨hu,hv⟩ := capSide104 hx hxy hi hd
  have h2 : (d^2).gcd G ∣ 4 :=
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ G)
      ((Nat.gcd_dvd_right _ G).trans (Nat.gcd_dvd_left _ _))).trans (sidePow104 2 hv)
  have hp := Nat.sub_pos_of_lt hxy
  have hh : d^2 * G ≤ 4*(y-x)^2 :=
    joinSide104 (by decide) (by positivity) (pow_dvd_pow_of_dvd hu 2) (Nat.gcd_dvd_right _ _) h2
  have hflip : mass95 y x = mass95 x y := by
    unfold mass95
    rw [Nat.gcd_comm y x, Nat.gcd_comm (y+1), Nat.gcd_comm (y+2)]
  have hQ : N*mass95 x y = block95 y := by rw [←hflip]; exact splitGap95 y x
  have hB := Nat.le_of_dvd (show 0<2*(y-x) by positivity) (massGap95 hxy)
  have hC : (y-x)^3 < block95 y := by
    have h := Nat.pow_lt_pow_left (by omega : y-x<y) (by decide : 3≠0)
    unfold block95
    nlinarith
  apply Nat.lt_of_mul_lt_mul_right (a:=block95 y)
  calc
    d^2 * block95 y = S*(d^2*G)*mass95 x y := by rw [←hQ,←hn]; ring
    _ ≤ S*(4*(y-x)^2)*(2*(y-x)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hh) hB
    _ = 8*S*(y-x)^3 := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left hC (Nat.mul_pos (by decide) (tailPos95 (by omega) _ _))


theorem sideCube104 {x y E i : ℕ} (hx : 0<x) (hxy : x<y)
    (he : 0<E) (hi : i=0 ∨ i=2)
    (h : ∀ j : ℕ, j≤2 → j≠i → y+j ∣ E*(x+j)^3) :
    ((x+i).gcd (y+i))^3 < 8*E*(y+1) := by
  have cop (u : ℕ) : u.Coprime (u+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right u)
  have hy := hx.trans hxy
  have hp := Nat.sub_pos_of_lt hxy
  have hd (k : ℕ) (hl : k≤2) (hk : k≠i) : y+k∣E*(y-x)^3 := by
    apply (Nat.dvd_add_right (h k hl hk)).mp
    rw [←mul_add]
    apply dvd_mul_of_dvd_right
    rw [show y+k=x+k+(y-x) by omega]
    exact (by decide : Odd 3).nat_add_dvd_pow_add_pow (x+k) (y-x)
  have hg' : (x+i).gcd (y+i)∣y-x := by
    simpa only [show y+i-(x+i)=y-x by omega] using Nat.dvd_sub (Nat.gcd_dvd_right (x+i) (y+i)) (Nat.gcd_dvd_left _ _)
  have main (T : ℕ) (hl : T ∣ E*(y-x)^3)
      (hg : ((x+i).gcd (y+i)).gcd T ∣ 2) (hT : y*y≤T) :
      ((x+i).gcd (y+i))^3 < 8*E*(y+1) := by
    have hL := joinSide104 (by decide : 0<2^3) (by positivity : 0<E*(y-x)^3)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hg' 3) E) hl (sidePow104 3 hg)
    have hB : (y-x)^3 < (y+1)*T := by
      have h' := Nat.pow_lt_pow_left (by omega : y-x<y) (by decide : 3≠0)
      exact h'.trans_le (by rw [show y^3=y*(y*y) by ring]; exact Nat.mul_le_mul (by omega) hT)
    apply Nat.lt_of_mul_lt_mul_right (a:=T)
    rw [mul_assoc (8*E),mul_assoc 8]
    exact hL.trans_lt (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hB he) (by decide))

  rcases hi with rfl|rfl
  · let g := x.gcd y
    have hgy : g∣y := Nat.gcd_dvd_right _ _
    have hg : g.gcd ((y+1)*(y+2)) ∣ 2 := by
      let z := g.gcd ((y+1)*(y+2))
      have hz : z∣y := (Nat.gcd_dvd_left _ _).trans hgy
      have hh := Nat.Coprime.of_dvd_left hz (cop y)
      exact (Nat.dvd_add_right hz).mp (hh.dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _))
    exact main _ ((cop (y+1)).mul_dvd_of_dvd_of_dvd (hd 1 (by decide) (by decide)) (hd 2 (by decide) (by decide))) hg
      (Nat.mul_le_mul (by omega) (by omega))
  let g := (x+2).gcd (y+2)
  have hgy : g∣y+2 := Nat.gcd_dvd_right _ _
  have hg : g.gcd (y*(y+1)) ∣ 2 := by
    let z := g.gcd (y*(y+1))
    have hz : z∣y+2 := (Nat.gcd_dvd_left _ _).trans hgy
    have hh := Nat.Coprime.of_dvd_left hz (cop (y+1)).symm
    exact (Nat.dvd_add_right (hh.dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _))).mp hz
  exact main _ ((cop y).mul_dvd_of_dvd_of_dvd (hd 0 (by decide) (by decide)) (hd 1 (by decide) (by decide))) hg
    (Nat.mul_le_mul (by omega) (by omega))

private theorem sideBoundAux104 {g d E S X Y : ℕ} (he : 0<E) (hs : 0<S)
    (hx : 0<X) (hy : 0<Y) (hd : d^2<8*S) (h1 : X≤g*d+1)
    (h2 : g*Y≤12*E*(X^2+Y)) (h3 : g^3<8*E*Y) :
    X < 126*E*S := by
  by_cases hk : X≤17
  · have := Nat.mul_pos he hs
    rw [mul_assoc]
    omega
  by_cases ht : X^2<Y
  · have hg : g<24*E := by
      apply Nat.lt_of_mul_lt_mul_right (a:=Y)
      apply h2.trans_lt
      calc
        _ < 12*E*(2*Y) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
        _ = _ := by ring
    have hu : d≤3*S := by nlinarith
    have hh := Nat.mul_le_mul hg.le hu
    have := Nat.mul_pos he hs
    nlinarith
  have ha : g*Y ≤ 24*E*X^2 := by
    calc
      _ ≤ _ := h2
      _ ≤ 12*E*(2*X^2) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hb : g^2<14*E*X := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp
    apply Nat.lt_of_mul_lt_mul_right (a:=Y)
    calc
      _ = g^3*(g*Y) := by ring
      _ ≤ 8*E*Y*(24*E*X^2) := Nat.mul_le_mul h3.le ha
      _ < _ := by nlinarith [show 0<E^2*X^2*Y by positivity]
  have hc : 8*X^2≤9*(g*d)^2 := by nlinarith
  apply Nat.lt_of_mul_lt_mul_right (a:=8*X)
  calc
    _ = 8*X^2 := by ring
    _ ≤ _ := hc
    _ < 9*((14*E*X)*(8*S)) := by
      rw [mul_pow]
      exact Nat.mul_lt_mul_of_pos_left
        ((Nat.mul_le_mul_right _ hb.le).trans_lt (Nat.mul_lt_mul_of_pos_left hd (by positivity))) (by decide)
    _ = _ := by ring

theorem sideBound104 {x y m i E : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hi : i=0 ∨ i=2)
    (hd : x+i∣(y+i)^2) (he : 0<E)
    (h : ∀ j : ℕ, j≤2 → j≠i → y+j ∣ E*(x+j)^3) :
    x+1 < 126*E*tail95 y x 3 := by
  exact sideBoundAux104 he (tailPos95 (by omega) _ _) (by omega) (by omega : 0<y+1)
    (sideCost104 hx hxy hm hi hd) (by rw [(reduce98 (x+i) (y+i)).1]; omega)
    (side104 hx hxy he hi h) (sideCube104 hx hxy he hi h)


theorem sideHeight104 {x y m i E : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hi : i=0 ∨ i=2)
    (hd : x+i∣(y+i)^2) (he : 0<E)
    (h : ∀ j : ℕ, j≤2 → j≠i → y+j ∣ E*(x+j)^3) :
    y+1 < 756*E*(tail95 y x 3)^2 := by
  let S := tail95 y x 3
  have hc := (centerCost104 hx hxy hm 1).2
  have hu : edge96 x ≤ 2 := Nat.gcd_le_right _ (by decide)
  have hl := sideBound104 hx hxy hm hi hd he h
  calc
    _ < 3*(edge96 x*S)*(x+1) := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans_lt hc
    _ ≤ 3*(2*S)*(126*E*S) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hu)) hl.le
    _ = _ := by unfold S; ring

theorem sideSquare104 {x y m i : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hi : i=0 ∨ i=2)
    (hd : x+i∣(y+i)^2) :
    x+1 < 126*(tail95 y x 3)^2 ∧ y+1 < 756*(tail95 y x 3)^3 := by
  let S := tail95 y x 3
  have hs : 0<S := tailPos95 (by omega) _ _
  have h (j : ℕ) (hj : j≤2) (_ : j≠i) : y+j∣S*(x+j)^3 := by
    have hu : part95 (y+j) (x+j) 3 ∣ S := by
      unfold S tail95
      interval_cases j
      · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      exact dvd_mul_left _ _
    have ht := mul_dvd_mul hu (Nat.gcd_dvd_right (y+j) ((x+j)^3))
    rwa [part95,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at ht
  constructor
  · convert sideBound104 hx hxy hm hi hd hs h using 1
    unfold S
    ring
  convert sideHeight104 hx hxy hm hi hd hs h using 1
  unfold S
  ring

end Stage104
