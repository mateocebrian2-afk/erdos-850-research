import TraceRigid118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117
set_option maxHeartbeats 2600000

private theorem scalePowRigid118 {m u v : ℕ} {a k : ZMod m}
    (h : a^2=k*u*a-k^2*u*v) (n : ℕ) :
    a^(n+1) = ((coeffRigid118 u v (n+1)).1 : ZMod m)*k^n*a+
      ((coeffRigid118 u v (n+1)).2 : ZMod m)*k^(n+1) := by
  induction n with
  | zero => simp [coeffRigid118]
  | succ n ih =>
    rw [pow_succ a, ih]
    conv_rhs => rw [show coeffRigid118 u v (n+1+1)=
      (u*(coeffRigid118 u v (n+1)).1+(coeffRigid118 u v (n+1)).2,
        -(u:ℤ)*v*(coeffRigid118 u v (n+1)).1) by rfl]
    simp only [Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_natCast,pow_succ k]
    linear_combination ((coeffRigid118 u v (n+1)).1 : ZMod m)*k^n*h

theorem powRigid118 {m u v n : ℕ} {a k : ZMod m} (hn : 0<n)
    (h : a^2=k*u*a-k^2*u*v) :
    (a^n)^2 - k^n*(traceRigid118 u v n : ZMod m)*a^n + (k^2*u*v)^n = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let b := k*u-a
  have hb : b^2=k*u*b-k^2*u*v := by unfold b;linear_combination h
  have he : a*b=k^2*u*v := by unfold b;linear_combination -h
  have ht : a^(j+1)+b^(j+1)=k^(j+1)*(traceRigid118 u v (j+1) : ZMod m) := by
    rw [scalePowRigid118 h,scalePowRigid118 hb]
    unfold b traceRigid118
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,pow_succ k]
    ring
  change (a^(j+1))^2 - k^(j+1)*(traceRigid118 u v (j+1) : ZMod m)*a^(j+1) + (k^2*u*v)^(j+1) = 0
  rw [←ht,←he,mul_pow]
  ring

end Stage118
