import Main117

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117
set_option maxHeartbeats 2600000

def coeffRigid118 (u v : ℕ) : ℕ → ℤ × ℤ
  | 0 => (0,1)
  | n+1 => let (a,b) := coeffRigid118 u v n
           (u*a+b,-(u:ℤ)*v*a)

def traceRigid118 (u v n : ℕ) : ℤ :=
  u*(coeffRigid118 u v n).1+2*(coeffRigid118 u v n).2

theorem normRigid118 (u v n : ℕ) :
    (traceRigid118 u v n)^2 - 4*((u:ℤ)*v)^n =
      ((u:ℤ)^2-4*u*v)*(coeffRigid118 u v n).1^2 := by
  induction n with
  | zero => norm_num [traceRigid118,coeffRigid118]
  | succ n ih =>
    unfold traceRigid118 at *
    simp only [coeffRigid118,pow_succ ((u:ℤ)*v)] 
    linear_combination ((u:ℤ)*v)*ih

theorem dvdTraceRigid118 {n : ℕ} (u v : ℕ) (hn : 0<n) :
    (u:ℤ) ∣ traceRigid118 u v n := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [traceRigid118,coeffRigid118]
    exact ⟨_, show _ = (u:ℤ)*((u:ℤ)*(coeffRigid118 u v n).1+(coeffRigid118 u v n).2-
      2*v*(coeffRigid118 u v n).1) by ring⟩

private theorem residueRigid118 (v n : ℕ) :
    ((coeffRigid118 1 v (n+1)).1 : ZMod v) = 1 ∧
      ((coeffRigid118 1 v (n+1)).2 : ZMod v) = 0 := by
  induction n with
  | zero => simp [coeffRigid118]
  | succ n ih =>
    rw [coeffRigid118]
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_neg,ih.1,ih.2]
    simp

theorem strictRigid118 {v n : ℕ} (hv : 1<v) (hn : 0<n) :
    traceRigid118 1 v n ^2 < 4*(v:ℤ)^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  haveI : Fact (1<v) := ⟨hv⟩
  have ha : (coeffRigid118 1 v (k+1)).1 ≠ 0 := by
    intro he
    have hh := (residueRigid118 v k).1
    rw [he,Int.cast_zero] at hh
    exact zero_ne_one hh
  have h := normRigid118 1 v (k+1)
  norm_num at h
  have hneg : 1-4*(v:ℤ)<0 := by omega
  have hf := mul_neg_of_neg_of_pos hneg (sq_pos_of_ne_zero ha)
  exact sub_neg.mp (h.trans_lt hf)

end Stage118
