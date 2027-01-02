import Step106
/-! An integer correction in the spacing of two nearby powers controls
the gap between their roots. -/
namespace Stage107
set_option maxHeartbeats 2400000

private theorem signsFixed107 {u w : ℕ} (hu : 1<u) (hw : 0<w)
    {h : ℕ} (hl : 3≤h) (hh : h≤5) :
    let F := (u+w)^h-u^h
    let A := h*w*((u+w)^h+u^h-2)
    let B := (2*u+w)*F
    B < A ∧ u*A < u*B+(h-1)*w^2*F := by
  have he : u^h ≤ (u+w)^h := Nat.pow_le_pow_left (by omega) _
  have ht : 2≤(u+w)^h+u^h := by have := Nat.one_lt_pow (by omega : h≠0) hu;omega
  have ha : h*w*((u+w)^h+u^h-2)+2*h*w=h*w*((u+w)^h+u^h) := by
    linarith only [congrArg (h*w* ·) (Nat.sub_add_cancel ht)]
  dsimp only
  generalize ha' : h*w*((u+w)^h+u^h-2)=A at *
  have hf := Nat.sub_add_cancel he
  generalize hf' : (u+w)^h-u^h=F at *
  change (2*u+w)*F<A ∧ u*A<u*((2*u+w)*F)+(h-1)*w^2*F
  have hu' : 0<u := by omega
  have hv : w≤u*w^3 := by
    calc
      _ = 1*w^1 := by ring
      _ ≤ u*w^3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hw (by decide))
  have hv' : w≤u^2*w^3 := hv.trans
    (Nat.mul_le_mul_right _ (by nlinarith))
  have hv'' : w≤u^3*w^3 := hv'.trans
    (Nat.mul_le_mul_right _ (by nlinarith [Nat.mul_le_mul_left (u^2) hu.le]))
  have h3 : 2*w≤u*w^3 := by
    apply Nat.mul_le_mul hu
    simpa using Nat.pow_le_pow_right hw (by decide : 1≤3)
  have hf1 := congrArg ((2*u+w)* ·) hf
  have hf2 := congrArg (u*(2*u+w)* ·) hf
  have hf3 := congrArg (w^2* ·) hf
  have ha1 := congrArg (u* ·) ha
  interval_cases h <;> norm_num
  · constructor
    · linarith only [ha,hf1,h3,hw,show 0≤w^4 by positivity]
    linarith only [ha1,hf2,hf3,show 0<2*u^2*w^3+4*u*w^4+6*u*w+2*w^5 by positivity]
  · constructor
    · linarith only [ha,hf1,hv',hw,show 0≤10*u*w^4+3*w^5 by positivity]
    linarith only [ha1,hf2,hf3,show 0<2*u^3*w^3+8*u^2*w^4+9*u*w^5+8*u*w+3*w^6 by positivity]
  constructor
  · linarith only [ha,hf1,hv'',hw,show 0≤30*u^2*w^4+18*u*w^5+4*w^6 by positivity]
  linarith only [ha1,hf2,hf3,show 0<10*u^3*w^4+22*u^2*w^5+16*u*w^6+10*u*w+4*w^7 by positivity]

theorem rootGapFixed107 {u w x h : ℕ} (hu : 1<u) (hw : 0<w)
    (hl : 3≤h) (hh : h≤5)
    (he : (x+1)*((u+w)^h-u^h) = (u+w)^h+u^h-2) :
    u<(h-1)*w^2 := by
  let F := (u+w)^h-u^h
  have hp : 0<F := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by omega) (by omega))
  obtain ⟨h1,h2⟩ := signsFixed107 hu hw hl hh
  rw [←he] at h1 h2
  have h3 : 2*u+w+1≤h*w*(x+1) := by
    apply Nat.succ_le_of_lt
    apply Nat.lt_of_mul_lt_mul_right (a:=F)
    unfold F
    rwa [mul_assoc (h*w)]
  apply Nat.lt_of_mul_lt_mul_right (a:=F)
  unfold F
  linarith only [Nat.mul_le_mul_right (u*((u+w)^h-u^h)) h3,h2]

end Stage107
