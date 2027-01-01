import Mass91

namespace Stage91
open Stage90
set_option maxHeartbeats 1500000

/-- At p the remaining exponent after cutting at slope a/b is (b*s-a*r)₊. -/
def tailPart91 (x y a b : ℕ) := y^b / Nat.gcd (y^b) (x^a)

/-- Total remaining factor at rational slope a/b, over the three entries. -/
def tail91 (x y a b : ℕ) :=
  tailPart91 x y a b * tailPart91 (x+1) (y+1) a b * tailPart91 (x+2) (y+2) a b

theorem tailPartPos91 {x y a b : ℕ} (hy : 0 < y) : 0 < tailPart91 x y a b :=
  Nat.div_pos (Nat.gcd_le_left _ (by positivity)) (Nat.gcd_pos_of_pos_left _ (by positivity))

theorem tailPos91 {x y a b : ℕ} (hy : 0 < y) : 0 < tail91 x y a b :=
  Nat.mul_pos (Nat.mul_pos (tailPartPos91 hy) (tailPartPos91 (by omega))) (tailPartPos91 (by omega))

theorem tailPartVal91 {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (a b p : ℕ) :
    (tailPart91 x y a b).factorization p = b*y.factorization p - a*x.factorization p := by
  unfold tailPart91
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd (by positivity) (by positivity), Nat.factorization_pow,
    Nat.factorization_pow]
  simp only [Finsupp.tsub_apply,Finsupp.smul_apply,Finsupp.inf_apply,smul_eq_mul]
  omega

theorem tailWitness91 {x y a b : ℕ} (hx : 0 < x) (hxy : x < y) (ht : 1 < tail91 x y a b) :
    ∃ i p : ℕ, i ≤ 2 ∧ p.Prime ∧ p ∣ tail91 x y a b ∧
      a*(x+i).factorization p < b*(y+i).factorization p := by
  obtain ⟨p,hp,hpt⟩ := Nat.exists_prime_and_dvd ht.ne'
  have loc : ∃ i : ℕ, i ≤ 2 ∧ p ∣ tailPart91 (x+i) (y+i) a b := by
    rcases hp.dvd_mul.mp hpt with h|h
    · rcases hp.dvd_mul.mp h with h|h
      · exact ⟨0,by decide,h⟩
      exact ⟨1,by decide,h⟩
    exact ⟨2,by decide,h⟩
  obtain ⟨i,hi,hd⟩ := loc
  have hh := hp.factorization_pos_of_dvd (tailPartPos91 (by omega : 0 < y+i)).ne' hd
  rw [tailPartVal91 (by omega) (by omega)] at hh
  exact ⟨i,p,hi,hp,hpt,by omega⟩

private theorem profile {a b z r s : ℕ} (ha : 5*b ≤ a) (hz : z ≤ 1) :
    (a-b*z)*(s-5*r) + ((a-5*b)*z)*min r s ≤ (a-5*b)*s + (5-z)*(b*s-a*r) := by
  rcases le_or_gt s (5*r) with hh|hh
  · rw [Nat.sub_eq_zero_of_le hh,mul_zero,zero_add,mul_assoc]
    have hm : z*min r s ≤ s := (Nat.mul_le_mul_right _ hz).trans (by simp)
    exact (Nat.mul_le_mul_left _ hm).trans (Nat.le_add_right _ _)
  have ht : b*z ≤ a := (Nat.mul_le_mul_left b hz).trans (by rw [mul_one];omega)
  rw [min_eq_left (by omega : r ≤ s)]
  have he : b*s ≤ a*r+(b*s-a*r) := by omega
  have h : (0:ℤ) ≤ (5-(z:ℤ))*(a*r+((b*s-a*r:ℕ):ℤ)-(b:ℤ)*s) :=
    mul_nonneg (by omega) (sub_nonneg.mpr (by exact_mod_cast he))
  generalize (b*s-a*r) = t at *
  zify [ha,ht,hh.le,show z ≤ 5 by omega]
  linarith only [h]

private theorem localProfile {x y a b z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (ha : 5*b ≤ a) (hz : z ≤ 1) :
    (upperPart90 x y)^(a-b*z) * (Nat.gcd x y)^((a-5*b)*z) ∣
      y^(a-5*b) * (tailPart91 x y a b)^(5-z) := by
  have he := Nat.pos_of_dvd_of_pos (upperDvd91 x y) hy
  have ht := tailPartPos91 (x:=x) (a:=a) (b:=b) hy
  have hg := Nat.gcd_pos_of_pos_left y hx
  have hu (p : ℕ) : (upperPart90 x y).factorization p = y.factorization p - 5*x.factorization p := by
    simpa [tailPart91,upperPart90] using tailPartVal91 hx hy 5 1 p
  apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mp
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_pow,Nat.factorization_pow,Nat.factorization_pow,Nat.factorization_pow,
    Nat.factorization_gcd hx.ne' hy.ne']
  intro p
  simp only [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.inf_apply,smul_eq_mul,hu,
    tailPartVal91 hx hy]
  exact profile ha hz

/-- For z = 0 count only the excess. For z = 1 count the gcds as well.
    The tail corrects precisely for primes above the proposed threshold. -/
theorem tailDvd91 {x y a b z : ℕ} (hx : 0 < x) (hxy : x < y)
    (ha : 5*b ≤ a) (hz : z ≤ 1) :
    (excess90 x y)^(a-b*z) * (gMass91 x y)^((a-5*b)*z) ∣
      (y*(y+1)*(y+2))^(a-5*b) * (tail91 x y a b)^(5-z) := by
  have he : excess90 x y ∣ upperPart90 x y * upperPart90 (x+1) (y+1) *
      upperPart90 (x+2) (y+2) := by
    rw [mul_assoc]
    exact Nat.lcm_dvd (dvd_mul_right _ _)
      (dvd_mul_of_dvd_right (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)) _)
  have hy : 0 < y := hx.trans hxy
  have h0 := localProfile hx hy ha hz
  have h1 := localProfile (x:=x+1) (y:=y+1) (by omega) (by omega) ha hz
  have h2 := localProfile (x:=x+2) (y:=y+2) (by omega) (by omega) ha hz
  refine dvd_trans (mul_dvd_mul (pow_dvd_pow_of_dvd he _) (dvd_refl _)) ?_
  refine dvd_trans (dvd_of_eq ?_) (dvd_trans (mul_dvd_mul (mul_dvd_mul h0 h1) h2)
    (dvd_of_eq ?_))
  · unfold gMass91
    simp only [mul_pow]
    ring
  · unfold tail91
    simp only [mul_pow]
    ring

theorem tailBound91 {x y a b : ℕ} (hx : 0 < x) (hxy : x < y) (ha : 5*b ≤ a) :
    (excess90 x y)^a ≤ (y*(y+1)*(y+2))^(a-5*b) * (tail91 x y a b)^5 := by
  have hy := hx.trans hxy
  have ht := tailPos91 (x:=x) (a:=a) (b:=b) hy
  apply Nat.le_of_dvd (by positivity)
  simpa using tailDvd91 hx hxy ha (by decide : 0 ≤ 1)

theorem tailMass91 {x y a b : ℕ} (hx : 0 < x) (hxy : x < y) (ha : 5*b ≤ a) :
    (excess90 x y)^(a-b) * (gMass91 x y)^(a-5*b) ≤
      (y*(y+1)*(y+2))^(a-5*b) * (tail91 x y a b)^4 := by
  have hy := hx.trans hxy
  have ht := tailPos91 (x:=x) (a:=a) (b:=b) hy
  apply Nat.le_of_dvd (by positivity)
  simpa using tailDvd91 hx hxy ha (by decide : 1 ≤ 1)

end Stage91
#print axioms Stage91.tailBound91
#print axioms Stage91.tailMass91
#print axioms Stage91.tailWitness91
