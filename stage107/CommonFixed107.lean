import GapFixed107

/-! Any common exponent at least three for both endpoint multipliers
forces T to exceed a quartic in the lower start. -/
namespace Stage107
set_option maxHeartbeats 2000000

private theorem expandFixed107 (u w k : ℕ) :
    u^(k+1)+(k+1)*w*u^k ≤ (u+w)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.mul_le_mul_right (u+w) ih
    rw [←pow_succ] at h
    apply le_trans _ h
    rw [pow_succ u (k+1),pow_succ u k]
    linarith only [show 0≤(k+1)*w^2*u^k by positivity]

private theorem roomFixed107 {u w x h : ℕ} (hu : 1<u) (hw : 0<w)
    (hx : 6≤x) (hl : 3≤h)
    (he : (x+1)*((u+w)^h-u^h) = (u+w)^h+u^h-2) :
    x^6<u^h := by
  have hh : h*w*x < 2*u := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h≠0 by omega)
    have h1 := Nat.sub_add_cancel (Nat.pow_le_pow_left (show u≤u+w by omega) (k+1))
    have h2 := Nat.sub_add_cancel (show 2≤(u+w)^(k+1)+u^(k+1) by
      have := Nat.one_lt_pow (by omega : k+1≠0) hu
      omega)
    have hp : 0<u := by omega
    apply Nat.lt_of_mul_lt_mul_right (a:=u^k)
    have he' := Nat.mul_le_mul_left x (expandFixed107 u w k)
    change (x+1)*((u+w)^(k+1)-u^(k+1)) = (u+w)^(k+1)+u^(k+1)-2 at he
    rw [pow_succ u k] at he' h1 h2 he
    linarith only [he',h1,h2,he,congrArg (x* ·) h1]
  rcases le_or_gt h 5 with hk|hk
  · have hm := rootGapFixed107 hu hw hl hk he
    have hlw : h*x<2*(h-1)*w := by
      apply Nat.lt_of_mul_lt_mul_right (a:=w)
      linarith only [hh,hm]
    have h1 := Nat.mul_lt_mul_of_pos_right hlw (show 0<h*x by positivity)
    have h2 := Nat.mul_le_mul_left (2*(h-1)) hh.le
    have h3 := Nat.mul_le_mul_right (x^2) (show 4*(h-1)≤h^2 by
      interval_cases h <;> decide)
    have h4 : x^2<u := by
      apply Nat.lt_of_mul_lt_mul_left (a:=4*(h-1))
      linarith only [h1,h2,h3]
    rw [show x^6=(x^2)^3 by ring]
    exact (Nat.pow_lt_pow_left h4 (by decide : 3≠0)).trans_le
      (Nat.pow_le_pow_right (by omega) hl)
  have h4 : x<u := by
    have := Nat.mul_le_mul_right x (Nat.mul_le_mul (show 6≤h by omega) hw)
    nlinarith
  exact (Nat.pow_lt_pow_left h4 (by decide : 6≠0)).trans_le
    (Nat.pow_le_pow_right (by omega) hk)

theorem quarticFixed107 {x t a c h : ℕ} (hx : 6≤x) (ht : 0<t)
    (he : 3≤h) (ha : 2*a^h=2+t*(x+1)*(x+2)) (hc : 2*c^h=2+t*x*(x+1)) :
    (x-1)*x*(x+2)*(x+3)<t := by
  have hl : a^h=c^h+t*(x+1) := by linarith only [ha,hc]
  have h1 : c<a := by
    by_contra! ha'
    have := Nat.pow_le_pow_left ha' h
    have := show 0<t*(x+1) by positivity
    omega
  have h2 : 1<c := by
    by_contra! h'
    have h3 := Nat.pow_le_pow_left h' h
    rw [one_pow] at h3
    have := show 0<t*x*(x+1) by positivity
    omega
  obtain ⟨w,hw'⟩ := Nat.exists_eq_add_of_le h1.le
  have hw : 0<w := by omega
  subst a
  have hd : (x+1)*((c+w)^h-c^h)=(c+w)^h+c^h-2 := by
    rw [show (c+w)^h-c^h=t*(x+1) by omega]
    apply Nat.eq_sub_of_add_eq
    linarith only [hl,hc]
  have hh := roomFixed107 h2 hw hx he hd
  by_contra! hn
  have h3 := Nat.mul_le_mul_right (x+1) (Nat.mul_le_mul_right x hn)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hx
  rw [show 6+m-1=5+m by omega] at h3
  linarith only [h3,hc,hh,show 0≤m by omega,show 0≤m^2 by positivity,
    show 0≤m^3 by positivity,show 0≤m^4 by positivity,show 0≤m^5 by positivity,
    show 0≤m^6 by positivity]
end Stage107
