import Joint104

/-! No absolute threshold. Either the center has a decrease by a
factor exceeding two, or some increase has factor above ten thirds. -/
namespace Stage104
open Stage95 Stage96 Stage98 Stage103 Stage97
set_option maxHeartbeats 2500000

theorem decTen104 {x y : ℕ} (hx : 0<x) (hy : 0<y)
    (hu : ∀ p : ℕ, p.Prime → 3*y.factorization p ≤ 10*x.factorization p) :
    (part95 y x 3)^10 ∣ y := by
  have hp := partPos95 hy x 3
  apply (Nat.factorization_le_iff_dvd (by positivity) hy.ne').mp
  rw [Nat.factorization_pow]
  unfold part95
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd hy.ne' (by positivity),Nat.factorization_pow]
  intro p
  simp only [Finsupp.smul_apply,Finsupp.tsub_apply,Finsupp.inf_apply,smul_eq_mul]
  by_cases h : p.Prime
  · have := hu p h
    omega
  rw [Nat.factorization_eq_zero_of_not_prime y h]
  omega

private theorem small104 {a b c y : ℕ} (hy : 0<y) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h0 : a^10 ∣ y) (h1 : b^10 ∣ y+1) (h2 : c^10 ∣ y+2)
    (hs : y+1 < 48*(a*c)^3*b^2) : a=1 ∧ b=1 ∧ c=1 := by
  let m := max (max a b) c
  have hma : a≤m := le_trans (le_max_left a b) (le_max_left _ _)
  have hmb : b≤m := le_trans (le_max_right a b) (le_max_left _ _)
  have hmc : c≤m := le_max_right _ _
  have hm : m=a ∨ m=b ∨ m=c := by unfold m; omega
  have hle : m^10≤48*(a*c)^3*b^2 := by
    have hu := Nat.le_of_dvd hy h0
    have hv := Nat.le_of_dvd (by omega : 0<y+1) h1
    have hw := Nat.le_of_dvd (by omega : 0<y+2) h2
    rcases hm with he|he|he <;> rw [he] <;> omega
  have hmm : m≤6 := by
    have mp : 0<m := by omega
    have ht : m^10≤48*(m*m)^3*m^2 :=
      hle.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.mul_le_mul hma hmc) _)) (Nat.pow_le_pow_left hmb _))
    have hu : m^2≤48 := by
      apply Nat.le_of_mul_le_mul_right _ (show 0<m^8 by positivity)
      convert ht using 1 <;> ring
    nlinarith
  have hd {z : ℕ} (hz : z^10∣1 ∨ z^10∣2) : z≤1 := by
    by_contra! h
    have hp := Nat.pow_le_pow_left (by omega : 2≤z) 10
    rcases hz with hh|hh
    · have := Nat.le_of_dvd (by decide : 0<1) hh
      omega
    have := Nat.le_of_dvd (by decide : 0<2) hh
    omega
  have hab : a=b → a≤1 := by rintro rfl; exact hd (Or.inl ((Nat.dvd_add_right h0).mp h1))
  have hac : a=c → a≤1 := by rintro rfl; exact hd (Or.inr ((Nat.dvd_add_right h0).mp h2))
  have hbc : b=c → b≤1 := by rintro rfl; exact hd (Or.inl ((Nat.dvd_add_right h1).mp h2))
  have ha6 : a≤6 := by omega
  have hb6 : b≤6 := by omega
  have hc6 : c≤6 := by omega
  clear h0 h1 h2 hs hy hm hma hmb hmc hmm
  unfold m at hle
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    first | omega | revert hle; decide

theorem cubicHeight104 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hd : x+1 ∣ (y+1)^2) :
    y+1 < 48*(outsideCube104 x y)^3*(part95 (y+1) (x+1) 3)^2 := by
  let S := tail95 y x 3
  let E := outsideCube104 x y
  let B := part95 (y+1) (x+1) 3
  let t := reducedStep96 x y m
  have he : edge96 x ≤ 2 := Nat.gcd_le_right _ (by decide)
  have ht : 0<t := by
    have hu := upperScaleEq97 hx hxy hm
    have hv : 0<upperScale97 x y := Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hx)
      (tailPos95 (hx.trans hxy) x 1)
    exact Nat.pos_of_mul_pos_right (b:=block95 y) (by unfold t; rw [←hu]; exact Nat.mul_pos hv (by omega))
  have hh : part95 (x+1) (y+1) 2=1 := by
    rw [part95,Nat.gcd_eq_left hd,Nat.div_self (by omega)]
  have hj := joint104 hx hxy hm
  rw [hh,one_pow,mul_one] at hj
  have hc := (centerCost104 hx hxy hm 1).2
  have hl : x+1<4*2*E*S :=
    ((Nat.le_mul_of_pos_right _ (show 0<t^3 by positivity)).trans_lt hj).trans_le
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)))
  have hp : S = E*B := by unfold S E B outsideCube104 tail95; ring
  calc
    _ < 3*(edge96 x*S)*(x+1) := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans_lt hc
    _ ≤ 3*(2*S)*(4*2*E*S) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he)) hl.le
    _ = _ := by rw [hp]; unfold E B; ring

theorem strict104 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (hd : x+1 ∣ (y+1)^2) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣x+i ∧
      10*(x+i).factorization p < 3*(y+i).factorization p := by
  by_contra hn
  have hu (i : ℕ) (hi : i≤2) : (part95 (y+i) (x+i) 3)^10∣y+i := by
    apply decTen104 (by omega) (by omega)
    intro p hp
    by_contra! h
    have hr : upperRad95 y ∣ y-x := by rw [hm]; exact dvd_mul_left _ _
    have hv := Nat.dvd_of_factorization_pos (show (y+i).factorization p≠0 by omega)
    exact hn ⟨i,p,hi,hp,(upperInclusion95 hxy).mpr hr i hi p hp hv,h⟩
  have hy := hx.trans hxy
  obtain ⟨h0,h1,h2⟩ := small104 hy (partPos95 hy x 3)
    (partPos95 (by omega : 0<y+1) (x+1) 3) (partPos95 (by omega : 0<y+2) (x+2) 3)
    (hu 0 (by decide)) (hu 1 (by decide)) (hu 2 (by decide))
    (cubicHeight104 hx hxy hm hd)
  apply noCube103 hx hxy
  intro i hi
  have hh : part95 (y+i) (x+i) 3=1 := by
    interval_cases i
    · exact h0
    · exact h1
    exact h2
  have hv : part95 (y+i) (x+i) 3 * Nat.gcd (y+i) ((x+i)^3) = y+i :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  rw [hh,one_mul] at hv
  exact (dvd_of_eq hv.symm).trans (Nat.gcd_dvd_right _ _)

/-- Under the cap on upper prime multiplicities only a decrease beyond
two can prevent extraction of a missing prime at the center. -/
theorem strictEscape104 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hl : ∀ p : ℕ, p.Prime → p∣y+1 →
      (x+1).factorization p ≤ 2*(y+1).factorization p)
    (hu : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p∣y+i →
      3*(y+i).factorization p ≤ 10*(x+i).factorization p) :
    ∃ p : ℕ, p∣x+1 ∧ ¬p∣y+1 ∧ Escape96 x y p := by
  have hd : ¬ x+1 ∣ (y+1)^2 := by
    intro hd
    obtain ⟨i,p,hi,hp,_,hh⟩ := strict104 hx hxy hm hd
    have hv := Nat.dvd_of_factorization_pos (show (y+i).factorization p≠0 by omega)
    exact (hu i hi p hp hv).not_gt hh
  obtain ⟨p,hp,he,hj⟩ := witness103 (by omega : 0<x+1) (by omega : 0<y+1)
    (show ¬(x+1)^1∣(y+1)^2 by simpa)
  rw [one_mul] at hj
  have hv : ¬p∣y+1 := fun hh => (hl p hp hh).not_gt hj
  exact ⟨p,he,hv,siteEscape96 hxy (by decide : 1≤2) hp he hv⟩

end Stage104
