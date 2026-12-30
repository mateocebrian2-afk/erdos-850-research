import Normal29
namespace Cubic850.N29
open Finset
set_option linter.unusedSectionVars false

/-- Truncated Legendre sum, with arbitrarily many powers. -/
theorem factorialTrunc {p : ℕ} (hp : p.Prime) (d n : ℕ) :
    (∑ j ∈ range d,n/p^(j+1)) ≤ padicValNat p n.factorial := by
  letI : Fact p.Prime := ⟨hp⟩
  have h (x : ℕ) : padicValNat p x.factorial = x/p + padicValNat p (x/p).factorial :=
    (padicValNat_mul_div_factorial x).symm.trans (by rw [padicValNat_factorial_mul]; omega)
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ',h n]
    have hh := ih (n/p)
    rw [show p^(0+1) = p by simp]
    simp only [Nat.div_div_eq_div_mul,←pow_succ'] at hh
    simpa [Nat.add_comm] using Nat.add_le_add_right hh (n/p)

noncomputable def geom (p d : ℕ) : ℝ := ∑ j ∈ range d,1/(p:ℝ)^(j+1)

theorem realFact {p : ℕ} (hp : p.Prime) (d n : ℕ) :
    geom p d*(n:ℝ)-d ≤ padicValNat p n.factorial := by
  have h (j : ℕ) :
      (1/(p:ℝ)^(j+1))*(n:ℝ)-1 ≤ (↑(n/p^(j+1)):ℝ) := by
    have hh := Nat.div_add_mod n (p^(j+1))
    have hh' := Nat.mod_lt n (pow_pos hp.pos _ : 0 < p^(j+1))
    have h1 : (n:ℝ) = (p:ℝ)^(j+1)*(↑(n/p^(j+1)):ℝ)+(↑(n%p^(j+1)):ℝ) := by
      exact_mod_cast hh.symm
    have h2 : (↑(n%p^(j+1)):ℝ) < (p:ℝ)^(j+1) := by exact_mod_cast hh'
    have hpos : 0 < (p:ℝ)^(j+1) := pow_pos (by exact_mod_cast hp.pos) _
    rw [one_div,mul_comm]
    have hh : (n:ℝ)/(p:ℝ)^(j+1) ≤ (↑(n/p^(j+1)):ℝ)+1 :=
      (div_le_iff₀ hpos).mpr (by nlinarith only [h1,h2])
    rw [←div_eq_mul_inv]
    linarith only [hh]
  have hh := sum_le_sum (s:=range d) (fun j (_ : j ∈ range d) => h j)
  rw [sum_sub_distrib,←sum_mul,sum_const,card_range,nsmul_eq_mul,mul_one] at hh
  exact hh.trans (by exact_mod_cast factorialTrunc hp d n)

theorem rewardLower {p : ℕ} (hp : p.Prime) (d n : ℕ) :
    (1+geom p d)*((n:ℝ)^2-n)-2*d*n ≤ (reward p n:ℝ) := by
  have h := sum_le_sum (s:=(univ : Finset (Fin n))) (fun i (_ : i ∈ univ) => realFact hp d i.val)
  rw [sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have hs : 2*(∑ i : Fin n,(i.val:ℝ)) = (n:ℝ)^2-n := by
    have hh (a : ℕ) : ∑ i ∈ range a, (i:ℝ) = a*((a:ℝ)-1)/2 := by
      induction a with
      | zero => simp
      | succ a ih => rw [sum_range_succ,ih];push_cast;ring
    rw [Fin.sum_univ_eq_sum_range (fun i => (i:ℝ)),hh]
    ring
  have hh := congrArg (fun x : ℝ => geom p d*x) hs
  unfold reward
  push_cast
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel, Nat.cast_succ] at *
    nlinarith only [h,hs,hh]

/-- Row-wise imbalance identity for three residue classes.
The singled-out class need not be the same size as either other class. -/
theorem rowThree (x y z : ℝ) :
    (x+y+z)^2/3+3/2*(x-(x+y+z)/3)^2 ≤ x^2+y^2+z^2 := by
  nlinarith only [sq_nonneg (y-z)]

/-- Preserve the imbalance of a distinguished residue when summing rows. -/
theorem tableThree {W : ℕ} (hW : 0 < W) (x y z : Fin W → ℝ) :
    (∑ k,(x k+y k+z k)^2)/3 +
      3/(2*(W:ℝ))*((∑ k,x k)-(∑ k,(x k+y k+z k))/3)^2 ≤
      (∑ k,(x k^2+y k^2+z k^2)) := by
  have h := sum_le_sum (s:=(univ : Finset (Fin W)))
    (fun k (_ : k ∈ univ) => rowThree (x k) (y k) (z k))
  rw [sum_add_distrib,←sum_div,←mul_sum] at h
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin W))
    (fun k => x k-(x k+y k+z k)/3) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_sub_distrib,←sum_div] at hc
  have hWr : 0 < (W:ℝ) := by exact_mod_cast hW
  have hdiv : ((∑ k,x k)-(∑ k,(x k+y k+z k))/3)^2/(W:ℝ) ≤
      ∑ k,(x k-(x k+y k+z k)/3)^2 := by
    apply (div_le_iff₀ hWr).mpr
    simpa [mul_comm] using hc
  have hh := mul_le_mul_of_nonneg_left hdiv (by norm_num : 0 ≤ (3/2:ℝ))
  have he : 3/(2*(W:ℝ))*((∑ k,x k)-(∑ k,(x k+y k+z k))/3)^2 =
      (3/2)*(((∑ k,x k)-(∑ k,(x k+y k+z k))/3)^2/(W:ℝ)) := by ring
  rw [he]
  linarith only [h,hh]

end Cubic850.N29
#print axioms Cubic850.N29.rewardLower
#print axioms Cubic850.N29.tableThree
