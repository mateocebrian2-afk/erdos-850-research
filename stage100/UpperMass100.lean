import Window99

/-! A bound for the weighted difference with an extra term for primes
still common after the first cancellation.  Weights need not be logarithms. -/
namespace Stage100
open Stage99
set_option maxHeartbeats 1500000

private theorem doubleCancel {A B : ℕ} (h : A ≤ B) (a b : ℕ) :
    (A*b - B*a) + min A (B-A) * min a (b-a) ≤ A*(b-a) := by
  have h1 := Nat.mul_le_mul (min_le_left A (B-A)) (min_le_right a (b-a))
  have h2 := Nat.mul_le_mul (min_le_right A (B-A)) (min_le_left a (b-a))
  have h3 := Nat.mul_le_mul_right a h
  rw [Nat.sub_mul] at h2
  rw [Nat.mul_sub] at h1 ⊢
  omega

theorem upperOriented100 {S : Finset ℕ} {w : ℕ → ℕ} {X Y : ℕ}
    (hx : 0<X) (hy : 0<Y) (h : mass99 S w X ≤ mass99 S w Y) :
    width99 S w X Y +
      min (mass99 S w X) (mass99 S w Y - mass99 S w X) *
        mass99 S w (X.gcd (frac99 Y X)) ≤
      mass99 S w X * mass99 S w (frac99 Y X) := by
  let A := mass99 S w X
  let B := mass99 S w Y
  change (∑ p ∈ S, w p*(A*Y.factorization p-B*X.factorization p)) +
      min A (B-A) * (∑ p ∈ S, w p*(X.gcd (frac99 Y X)).factorization p) ≤
      A*(∑ p ∈ S, w p*(frac99 Y X).factorization p)
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  rw [Nat.factorization_gcd hx.ne' (fracPos99 hy).ne',Finsupp.inf_apply,
      fracVal99 hy hx,mul_left_comm (min A (B-A)) (w p),←mul_add,mul_left_comm A (w p)]
  exact Nat.mul_le_mul_left _ (doubleCancel h _ _)

theorem massCancel100 {S : Finset ℕ} {w : ℕ → ℕ} {X Y : ℕ}
    (hx : 0<X) (hy : 0<Y) :
    mass99 S w (frac99 X Y) + mass99 S w (X.gcd Y) = mass99 S w X := by
  unfold mass99
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [←mul_add,Nat.factorization_gcd hx.ne' hy.ne',Finsupp.inf_apply,fracVal99 hx hy]
  congr 1
  omega

theorem upperMass100 {S : Finset ℕ} {w : ℕ → ℕ} {X Y : ℕ}
    (hx : 0<X) (hy : 0<Y) :
    width99 S w X Y ≤ min (mass99 S w X) (mass99 S w Y) *
      (max (mass99 S w X) (mass99 S w Y) - mass99 S w (X.gcd Y)) := by
  rcases le_total (mass99 S w X) (mass99 S w Y) with h|h
  · have hc := massCancel100 (S:=S) (w:=w) hy hx
    rw [Nat.gcd_comm] at hc
    rw [min_eq_left h,max_eq_right h,←hc,Nat.add_sub_cancel]
    exact (Nat.le_add_right _ _).trans (upperOriented100 hx hy h)
  have hc := massCancel100 (S:=S) (w:=w) hx hy
  rw [widthSymm99,min_eq_right h,max_eq_left h,←hc,Nat.add_sub_cancel]
  exact (Nat.le_add_right _ _).trans (upperOriented100 hy hx h)

theorem massPow100 (S : Finset ℕ) (w : ℕ → ℕ) (X s : ℕ) :
    mass99 S w (X^s) = s * mass99 S w X := by
  unfold mass99
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,mul_left_comm]

theorem widthPow100 (S : Finset ℕ) (w : ℕ → ℕ) (X Y s r : ℕ) :
    width99 S w (X^s) (Y^r) = (s*r)*width99 S w X Y := by
  unfold width99
  rw [Finset.mul_sum,massPow100,massPow100]
  apply Finset.sum_congr rfl
  intro p _
  rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,
      smul_eq_mul,smul_eq_mul,mul_left_comm (s*r) (w p),Nat.mul_sub (s*r)]
  congr 2 <;> ring

end Stage100
