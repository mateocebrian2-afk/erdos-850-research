import Mathlib.Tactic

namespace Stage75

/-- Choose the denominator degree by partitioning the gap w = d − bu
    into the intervals (3k−2)b < w ≤ (3k+1)b. The corresponding Padé
    numerator has degree 2k and the vanishing order is 3k+1.
    Both signed size budgets hold up to the height p^(b + floor(b/2)). -/
theorem choose75 (b u d : ℕ) (hb : 6≤b) (hu : 3≤u)
    (hbd : (u+2)*b<d) (hw : d-b*u≤40*b) :
    ∃ k : ℕ, 1≤k ∧ k≤13 ∧ b*(3*k+1)≤d ∧
      (b+b/2)*(2*k)+2+1≤b*(3*k+1) ∧
      2*((b+b/2)*k+2)+(d-b*u)+2≤2*(b*(3*k+1)) := by
  let w := d-b*u
  have hw0 : 2*b<w := by
    rw [add_mul,mul_comm u b] at hbd
    dsimp [w]
    omega
  have hw1 : w≤40*b := hw
  let y := w+2*b-1
  let k := y/(3*b)
  have h3b : 0<3*b := by omega
  have hy : y+1=w+2*b := by dsimp [y]; omega
  have hk1 : 1≤k := Nat.div_pos (by omega) h3b
  have hk2 : k<14 := (Nat.div_lt_iff_lt_mul h3b).mpr (by omega)
  have hl : k*(3*b)≤y := Nat.div_mul_le_self y (3*b)
  have hh : y<(k+1)*(3*b) := (Nat.div_lt_iff_lt_mul h3b).mp (Nat.lt_succ_self k)
  have hgap1 : b*(3*k+1) ≤ w+3*b := by
    rw [show b*(3*k+1)=k*(3*b)+b by ring]
    omega
  have hgap2 : w ≤ b*(3*k+1) := by
    rw [show (k+1)*(3*b)=b*(3*k+1)+2*b by ring] at hh
    omega
  have hbu := Nat.mul_le_mul_right b hu
  rw [mul_comm u b] at hbu
  have hheight : 2*((b+b/2)*k) ≤ 3*b*k := by
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right k (by omega)
  have hnk : b*(3*k+1)=3*b*k+b := by ring
  refine ⟨k,hk1,by omega,?_,?_,?_⟩
  · dsimp [w] at hw0 hgap1
    omega
  · rw [show (b+b/2)*(2*k)=2*((b+b/2)*k) by ring]
    omega
  · change 2*((b+b/2)*k+2)+w+2≤2*(b*(3*k+1))
    omega

end Stage75
#print axioms Stage75.choose75
