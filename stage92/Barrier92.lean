import One91

namespace Stage92
open Stage90 Stage91
set_option maxHeartbeats 1500000

/-- After removing the eighteenth power, the remaining primes are exactly
    those with a positive upper exponent strictly below the critical ratio. -/
theorem localBarrier92 {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (H : ∀ p : ℕ, p.Prime → 17*y.factorization p ≤ 90*x.factorization p) :
    ∃ k : ℕ, y = (upperPart90 x y)^18*k ∧
      ∀ p : ℕ, p.Prime → p∣y →
      (p∣k ↔ 17*y.factorization p < 90*x.factorization p) := by
  let e := upperPart90 x y
  have he : 0 < e := Nat.pos_of_dvd_of_pos (upperDvd91 x y) hy
  have val (p : ℕ) : e.factorization p = y.factorization p - 5*x.factorization p := by
    unfold e upperPart90
    rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd hy.ne' (by positivity),Nat.factorization_pow]
    simp only [Finsupp.tsub_apply,Finsupp.inf_apply,Finsupp.smul_apply,smul_eq_mul]
    omega
  have hd : e^18 ∣ y := by
    apply (Nat.factorization_le_iff_dvd (by positivity) hy.ne').mp
    rw [Nat.factorization_pow]
    intro p
    simp only [Finsupp.smul_apply,smul_eq_mul,val]
    by_cases hp : p.Prime
    · have h := H p hp
      omega
    rw [Nat.factorization_eq_zero_of_not_prime y hp]
    simp
  refine ⟨y/e^18,(Nat.mul_div_cancel' hd).symm,?_⟩
  intro p hp hpy
  have hu : 0 < y/e^18 := Nat.div_pos (Nat.le_of_dvd hy hd) (by positivity)
  have hs := hp.factorization_pos_of_dvd hy.ne' hpy
  have h := H p hp
  rw [hp.dvd_iff_one_le_factorization hu.ne', Nat.factorization_div hd, Nat.factorization_pow]
  simp only [Finsupp.tsub_apply,Finsupp.smul_apply,smul_eq_mul,val]
  omega

/-- A single bounded integer contains all prime factors at all positions
    whose increase is strictly below 90/17, provided none exceeds 90/17. -/
theorem budget92 {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hY : (x+1)^2 ≤ y+1)
    (h2 : 2 ∣ y → 2 ∣ x)
    (H : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime →
      17*(y+i).factorization p ≤ 90*(x+i).factorization p) :
    ∃ K : ℕ, 0<K ∧ K<7573500^6 ∧ y*(y+1)*(y+2)=(excess90 x y)^18*K ∧
      ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p∣y+i →
      17*(y+i).factorization p < 90*(x+i).factorization p → p∣K := by
  have hy := hx.trans hxy
  have localH (i : ℕ) (hi : i≤2) := localBarrier92 (by omega : 0<x+i)
    (by omega : 0<y+i) (H i hi)
  obtain ⟨a,ha,pa⟩ := localH 0 (by decide)
  obtain ⟨b,hb,pb⟩ := localH 1 (by decide)
  obtain ⟨c,hc,pc⟩ := localH 2 (by decide)
  simp only [Nat.add_zero] at ha
  have hP : y*(y+1)*(y+2)=(excess90 x y)^18*(a*b*c) := by
    rw [excessProduct91 h2,mul_pow,mul_pow]
    calc
      _ = (upperPart90 x y ^18*a)*(upperPart90 (x+1) (y+1)^18*b)*
            (upperPart90 (x+2) (y+2)^18*c) := by rw [←ha,←hb,←hc]
      _ = _ := by ring
  have he := (common91 (x:=x) hy).1
  refine ⟨a*b*c,Nat.pos_of_mul_pos_left (hP ▸ (by positivity : 0 < y*(y+1)*(y+2))),?_,hP,?_⟩
  · have hs := upperSquare91 hx hxy hY h2
    apply Nat.lt_of_mul_lt_mul_left (a:=(excess90 x y)^18)
    calc
      _ = y*(y+1)*(y+2) := hP.symm
      _ < (y+1)^3 := by nlinarith
      _ < (7573500^2 * (excess90 x y)^6)^3 := Nat.pow_lt_pow_left hs (by decide)
      _ = _ := by ring
  · intro i hi p hp hpy h
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((pa p hp hpy).mpr h) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((pb p hp hpy).mpr h) _) _
    · exact dvd_mul_of_dvd_right ((pc p hp hpy).mpr h) _

end Stage92
#print axioms Stage92.budget92
