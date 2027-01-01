import Spread99

/-! A joint constraint on the reduced fractions at all three positions.
The entries may have arbitrary prime support and the fractions need not
be in lowest terms. -/
namespace Stage103
set_option maxHeartbeats 1300000

private theorem bernoulli103 (a s : ℕ) :
    (a+1)^(s+1) ≤ a^s*(a+1)+s*(a+1)^s := by
  induction s with
  | zero => simp
  | succ n ih =>
    have h := Nat.pow_le_pow_left (show a≤a+1 by omega) n
    calc
      _ ≤ (a^n*(a+1)+n*(a+1)^n)*(a+1) := by
        rw [pow_succ (a+1) (n+1)]
        exact Nat.mul_le_mul_right _ ih
      _ = a^(n+1)*(a+1)+n*(a+1)^(n+1)+a^n*(a+1) := by ring
      _ ≤ a^(n+1)*(a+1)+n*(a+1)^(n+1)+(a+1)^n*(a+1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
      _ = _ := by ring

private theorem compare103 {a b r s : ℕ} (h : a<b) (hr : 0<r) (hrs : r≤s) :
    a^s*(b+1)^r < (a+1)^s*b^r := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hrs
  have hh : a*(b+1)<(a+1)*b := by rw [mul_add,add_mul,mul_one,one_mul]; omega
  calc
    _ = a^t*(a*(b+1))^r := by rw [mul_pow,pow_add]; ring
    _ ≤ (a+1)^t*(a*(b+1))^r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ < (a+1)^t*((a+1)*b)^r :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hh hr.ne') (by positivity)
    _ = _ := by rw [mul_pow,pow_add]; ring

theorem curvatureProduct103 {a b r s P Q : ℕ} (ha : 0<a) (hab : a<b)
    (hr : 0<r) (hrs : r≤s) (hp : 0<P)
    (he : P*(a^s*(b+1)^r)=Q*((a+1)^s*b^r)) :
    Q<P ∧ a+1<s*P := by
  have hqp : Q<P := by
    have hh := Nat.mul_lt_mul_of_pos_left (compare103 hab hr hrs) hp
    rw [he] at hh
    exact Nat.lt_of_mul_lt_mul_right hh
  have hlt : P*a^s < Q*(a+1)^s := by
    apply Nat.lt_of_mul_lt_mul_right (a:=b^r)
    rw [mul_assoc,mul_assoc Q,←he]
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) hr.ne') (by positivity)) hp
  have hh : (Q+1)*(a+1)^(s+1)<Q*(a+1)^(s+1)+s*P*(a+1)^s := by
    calc
      _ ≤ P*(a+1)^(s+1) := Nat.mul_le_mul_right _ hqp
      _ ≤ P*(a^s*(a+1)+s*(a+1)^s) := Nat.mul_le_mul_left _ (bernoulli103 a s)
      _ = P*a^s*(a+1)+s*P*(a+1)^s := by ring
      _ < Q*(a+1)^s*(a+1)+s*P*(a+1)^s :=
        Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hlt (by omega)) _
      _ = _ := by ring
  rw [add_mul,one_mul,add_lt_add_iff_left,pow_succ'] at hh
  exact ⟨hqp,Nat.lt_of_mul_lt_mul_right hh⟩

/-- Twice the logarithmic change at the center is compared with the
sum of the changes at the two endpoints. The powers 1 ≤ r ≤ s are free. -/
theorem curvature103 {x y r s : ℕ} {U V : ℕ → ℕ} (hx : 0<x) (hxy : x<y)
    (hr : 0<r) (hrs : r≤s) (hu : ∀ i : ℕ, i≤2 → 0<U i)
    (h : ∀ i : ℕ, i≤2 → (x+i)^s*U i=(y+i)^r*V i) :
    (x+1)^2 < s*(U 0*(V 1)^2*U 2) := by
  have hv : 0<V 1 := by
    apply Nat.pos_of_mul_pos_left (a:=(y+1)^r)
    rw [←h 1 (by decide)]
    exact Nat.mul_pos (by positivity) (hu 1 (by decide))
  have he : x*(x+2)+1=(x+1)^2 := by ring
  have hf : y*(y+2)+1=(y+1)^2 := by ring
  rw [←he]
  refine (curvatureProduct103 (b:=y*(y+2)) (r:=r) (Q:=V 0*(U 1)^2*V 2)
    (by positivity) (by nlinarith) hr hrs
    (Nat.mul_pos (Nat.mul_pos (hu 0 (by decide)) (by positivity)) (hu 2 (by decide))) ?_).2
  rw [he,hf]
  have h0 : x^s*U 0=y^r*V 0 := h 0 (by decide)
  calc
    _ = (x^s*U 0)*((y+1)^r*V 1)^2*((x+2)^s*U 2) := by
      rw [mul_pow,mul_pow,←pow_mul,←pow_mul,mul_comm 2 r]
      ring
    _ = (y^r*V 0)*((x+1)^s*U 1)^2*((y+2)^r*V 2) := by
      rw [h0,←h 1 (by decide),h 2 (by decide)]
    _ = _ := by
      rw [mul_pow,mul_pow,←pow_mul,←pow_mul,mul_comm s 2]
      ring

end Stage103
