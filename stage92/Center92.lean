import Convex91

namespace Stage92
open Stage90 Stage91
set_option maxHeartbeats 1500000

theorem centerDvd92 {X Y a b : ℕ} (hx : 0 < X) (hy : 0 < Y) (hab : b ≤ a)
    (H : ∀ p : ℕ, p.Prime → b*Y.factorization p ≤ a*X.factorization p) :
    Y^b ∣ (X.gcd Y)^a := by
  have hg := Nat.gcd_pos_of_pos_left Y hx
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  rw [Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_gcd hx.ne' hy.ne']
  intro p
  simp only [Finsupp.smul_apply,Finsupp.inf_apply,smul_eq_mul]
  by_cases hp : p.Prime
  · rcases le_total (X.factorization p) (Y.factorization p) with h|h
    · rw [min_eq_left h]; exact H p hp
    · rw [min_eq_right h]; exact Nat.mul_le_mul_right _ hab
  rw [Nat.factorization_eq_zero_of_not_prime Y hp]
  simp

/-- Eliminate both the excess and the central gcd for any upper slope
    between five and 23/4, given a bound on Y gcd(X,Y). -/
theorem center92 {x y a b A : ℕ} (hx : 0 < x) (hxy : x < y)
    (h : (y+1)*(x+1).gcd (y+1) < A*(excess90 x y)^3)
    (hb : 0 < b) (ha : 5*b ≤ a) (hc : 8*a ≤ 46*b)
    (H : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime →
      b*(y+i).factorization p ≤ a*(x+i).factorization p) :
    (y+1)^(46*b-8*a) < A^a := by
  have g : (y+1)^b ≤ ((x+1).gcd (y+1))^a :=
    Nat.le_of_dvd (pow_pos (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos x)) _)
      (centerDvd92 (Nat.succ_pos x) (Nat.succ_pos y) (by omega) (H 1 (by decide)))
  have v : (excess90 x y)^a ≤ (y+1)^(3*(a-5*b)) := by
    rw [pow_mul]
    exact (convex91 hx hxy ha H).trans (Nat.pow_le_pow_left (by nlinarith) _)
  apply Nat.lt_of_mul_lt_mul_right (a:=(y+1)^(9*(a-5*b)))
  calc
    (y+1)^(46*b-8*a)*(y+1)^(9*(a-5*b)) = (y+1)^a*(y+1)^b := by
      rw [←pow_add,←pow_add, show 46*b-8*a+9*(a-5*b) = a+b by omega]
    _ ≤ ((y+1)*(x+1).gcd (y+1))^a := by
      rw [mul_pow]; exact Nat.mul_le_mul_left _ g
    _ < (A*(excess90 x y)^3)^a := Nat.pow_lt_pow_left h (by omega)
    _ = A^a*((excess90 x y)^a)^3 := by rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm 3 a]
    _ ≤ A^a*(y+1)^(9*(a-5*b)) := by
      rw [show 9*(a-5*b)=3*(a-5*b)*3 by omega, pow_mul (y+1) _ 3]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v _)

end Stage92
#print axioms Stage92.center92
