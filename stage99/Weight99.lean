import Center99
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Integer weights. The precision parameter allows p^k ≤ 2^(w p). -/
namespace Stage99
set_option maxHeartbeats 1500000

def mass99 (S : Finset ℕ) (w : ℕ → ℕ) (z : ℕ) := ∑ p ∈ S, w p*z.factorization p

def width99 (S : Finset ℕ) (w : ℕ → ℕ) (X Y : ℕ) :=
  ∑ p ∈ S, w p*(mass99 S w X*Y.factorization p - mass99 S w Y*X.factorization p)

def frac99 (u v : ℕ) := u/u.gcd v

theorem massUpper99 {S : Finset ℕ} {w : ℕ → ℕ} {z k : ℕ} (hz : 0<z)
    (hs : z.primeFactors ⊆ S) (hw : ∀ p∈S, p^k ≤ 2^(w p)) :
    z^k ≤ 2^(mass99 S w z) := by
  have he : (∏ p ∈ S, p ^ z.factorization p) = z := by
    refine Eq.trans (Finset.prod_subset hs ?_).symm (Nat.factorization_prod_pow_eq_self hz.ne')
    intro p _ hn
    have hh : z.factorization p=0 := by
      by_contra ht
      exact hn (show p∈z.factorization.support from Finsupp.mem_support_iff.mpr ht)
    rw [hh,pow_zero]
  calc
    _ = ∏ p ∈ S, (p^k)^z.factorization p := by
      conv_lhs => rw [←he,←Finset.prod_pow]
      exact Finset.prod_congr rfl fun p _ => by rw [←pow_mul,←pow_mul,mul_comm]
    _ ≤ ∏ p ∈ S, 2^(w p*z.factorization p) := by
      apply Finset.prod_le_prod (by intros; omega)
      intro p hp
      rw [pow_mul]
      exact Nat.pow_le_pow_left (hw p hp) _
    _ = _ := Finset.prod_pow_eq_pow_sum S (fun p => w p*z.factorization p) 2

theorem fracVal99 {u v : ℕ} (hu : 0<u) (hv : 0<v) (p : ℕ) :
    (frac99 u v).factorization p = u.factorization p - v.factorization p := by
  rw [frac99,Nat.factorization_div (Nat.gcd_dvd_left _ _),Finsupp.tsub_apply,
      Nat.factorization_gcd hu.ne' hv.ne',Finsupp.inf_apply]
  omega

theorem fracPos99 {u v : ℕ} (hu : 0<u) : 0<frac99 u v :=
  Nat.div_pos (Nat.gcd_le_left v hu) (Nat.gcd_pos_of_pos_left v hu)

theorem fracSupp99 {u v : ℕ} (hu : 0<u) (r : ℕ) :
    (frac99 (u^r) v).primeFactors ⊆ u.primeFactors := by
  intro p hp
  have hh := Nat.prime_of_mem_primeFactors hp
  have hd : frac99 (u^r) v ∣ u^r := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  exact Nat.mem_primeFactors.mpr ⟨hh,hh.dvd_of_dvd_pow
    ((Nat.dvd_of_mem_primeFactors hp).trans hd),hu.ne'⟩

theorem widthSymm99 (S : Finset ℕ) (w : ℕ → ℕ) (X Y : ℕ) :
    width99 S w X Y = width99 S w Y X := by
  let A := mass99 S w X
  let B := mass99 S w Y
  have hh (p : ℕ) :
      w p*(A*Y.factorization p - B*X.factorization p)+ B*(w p*X.factorization p) =
      w p*(B*X.factorization p - A*Y.factorization p)+ A*(w p*Y.factorization p) := by
    rw [mul_left_comm B (w p), mul_left_comm A (w p),←mul_add,←mul_add]
    congr 1
    omega
  have he := Finset.sum_congr (s₁:=S) rfl (fun p _ => hh p)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at he
  change width99 S w X Y + B*A = width99 S w Y X + A*B at he
  rw [mul_comm B A] at he
  exact Nat.add_right_cancel he

private theorem linUpper {r s A B e : ℕ} (h : r*B≤s*A+e) (x y : ℕ) :
    A*(r*y-s*x) ≤ r*(A*y-B*x)+e*x := by
  have he := Nat.mul_le_mul_right x h
  rw [add_mul,mul_assoc r B,mul_comm s A,mul_assoc A s] at he
  rw [Nat.mul_sub,Nat.mul_sub,mul_left_comm A r]
  omega

private theorem linLower {r s A B e : ℕ} (h : s*A≤r*B+e) (x y : ℕ) :
    A*(s*x-r*y) ≤ r*(B*x-A*y)+e*x := by
  have he := Nat.mul_le_mul_right x h
  rw [add_mul,mul_assoc r B,mul_comm s A,mul_assoc A s] at he
  rw [Nat.mul_sub,Nat.mul_sub,mul_left_comm A r]
  omega

theorem widthApprox99 {S : Finset ℕ} {w : ℕ → ℕ} {X Y r s e : ℕ}
    (hx : 0<X) (hy : 0<Y)
    (hu : r*mass99 S w Y ≤ s*mass99 S w X + e)
    (hv : s*mass99 S w X ≤ r*mass99 S w Y + e) :
    mass99 S w X * max (mass99 S w (frac99 (Y^r) (X^s)))
        (mass99 S w (frac99 (X^s) (Y^r))) ≤
      r*width99 S w X Y + e*mass99 S w X := by
  let A := mass99 S w X
  let B := mass99 S w Y
  have hmx (a b c : ℕ) : a*max b c = max (a*b) (a*c) := by
    rcases le_total b c with h|h
    · rw [max_eq_right h,max_eq_right (Nat.mul_le_mul_left a h)]
    rw [max_eq_left h,max_eq_left (Nat.mul_le_mul_left a h)]
  rw [hmx]
  apply max_le
  · change A*(∑ p ∈ S, w p*(frac99 (Y^r) (X^s)).factorization p) ≤
      r*(∑ p ∈ S, w p*(A*Y.factorization p-B*X.factorization p))+
      e*(∑ p ∈ S, w p*X.factorization p)
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p _
    rw [fracVal99 (pow_pos hy _) (pow_pos hx _), Nat.factorization_pow,Nat.factorization_pow,
        Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,
        mul_left_comm A (w p),mul_left_comm r (w p),mul_left_comm e (w p),←mul_add]
    exact Nat.mul_le_mul_left _ (linUpper hu _ _)
  · rw [widthSymm99]
    change A*(∑ p ∈ S, w p*(frac99 (X^s) (Y^r)).factorization p) ≤
      r*(∑ p ∈ S, w p*(B*X.factorization p-A*Y.factorization p))+
      e*(∑ p ∈ S, w p*X.factorization p)
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p _
    rw [fracVal99 (pow_pos hx _) (pow_pos hy _), Nat.factorization_pow,Nat.factorization_pow,
        Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,
        mul_left_comm A (w p),mul_left_comm r (w p),mul_left_comm e (w p),←mul_add]
    exact Nat.mul_le_mul_left _ (linLower hv _ _)

end Stage99
