import LeftPure106

/-! The integer measuring the endpoint discrepancy divided by the product
of the lower block is positive and bounds the common multiplier. -/
namespace Stage106
set_option maxHeartbeats 2300000

private theorem positivePure106 {x y u v : ℕ} (hx : 6≤x) (hxy : x<y)
    (hu : 6*x≤u) (ha : x^6=y*u) (hb : (x+2)^6=(y+2)*v) :
    x*u+64*(x+1) < (x+2)*v := by
  have hy : 0<y := by omega
  have ha' : (x+2)^5*u ≤ x^5*v := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<y*(y+2) by positivity)
    have h := Nat.mul_le_mul_right (x^5*(x+2)^5) hxy.le
    linarith only [h,congrArg (((y+2)*(x+2)^5)* ·) ha,congrArg ((y*x^5)* ·) hb]
  apply Nat.lt_of_mul_lt_mul_left (a:=x^5)
  have he : x^6+12*x^5+60*x^4 ≤ (x+2)^6 := by
    linarith only [show 0≤160*x^3+240*x^2+192*x by positivity]
  have hi := Nat.mul_le_mul_right u he
  have hu' := Nat.mul_le_mul_left (12*x^5) hu
  linarith only [Nat.mul_le_mul_left (x+2) ha',hi,hu',
    Nat.mul_le_mul_left (60*x^4) hu,show 0<x^5 by positivity,show 0≤x^6 by positivity]

private theorem comparePure106 {x : ℕ} (hx : 6≤x) :
    4*((x+2)^7)<69*(x*(x+1)*(x+2))^2+4*x^7 := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hx
  linarith only [show 0≤z by omega,show 0≤z^2 by positivity,
    show 0≤z^3 by positivity,show 0≤z^4 by positivity,show 0≤z^5 by positivity,
    show 0≤z^6 by positivity]

theorem heightPure106 {x y u v t : ℕ} (hx : 6≤x) (hxy : x<y)
    (hc : x+1∣y+1) (hr : x+2∣y+2) (ha : x^6=y*u) (hb : (x+2)^6=(y+2)*v)
    (ht : 2*y=2*x+t*(x*(x+1)*(x+2))) : t≤68 := by
  have hu := leftPure106 hx hxy hc hr ha (show y+2∣(x+2)^6 from ⟨v,hb⟩)
  have hp := positivePure106 hx hxy hu ha hb
  let P := x*(x+1)*(x+2)
  let A := 8*(3*(x+1)^2+13)+t*u
  have hP : 0<P := by unfold P; positivity
  have he : P*A+2*(x*u+64*(x+1)) = P*(t*v)+2*((x+2)*v) := by
    unfold A P
    linarith only [ha,hb,congrArg (u * ·) ht,congrArg (v * ·) ht]
  have hh : t*v<A := Nat.lt_of_mul_lt_mul_left (a:=P) (by omega)
  have hh' := Nat.mul_le_mul_left P (Nat.succ_le_of_lt hh)
  have hm : P+2*(x*u+64*(x+1)) ≤ 2*((x+2)*v) := by
    linarith only [he,hh']
  have hh2 : P*y+2*x^7 < 2*(x+2)^7 := by
    have hu' := Nat.mul_le_mul_right y hm
    have hv : 0<v := Nat.pos_of_mul_pos_left (a:=y+2) (by rw [←hb]; positivity)
    linarith only [hu',congrArg (x* ·) ha,congrArg ((x+2)* ·) hb,
      show 0<(x+2)*v by positivity,show 0≤(x+1)*y by positivity]
  have ht' : 2*y=2*x+t*P := ht
  by_contra! h
  have hh3 : 69*P^2 ≤ t*P^2 := Nat.mul_le_mul_right _ h
  have h4 : 4*(x+2)^7<69*P^2+4*x^7 := comparePure106 hx
  linarith only [hh2,congrArg (P * ·) ht',hh3,h4,show 0≤P*x by positivity]
end Stage106
