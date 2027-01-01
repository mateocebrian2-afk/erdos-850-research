import Gap95

/-! Collapse all integer tails in a given direction to a single gcd
    with a power of the common difference. -/
namespace Stage95
set_option maxHeartbeats 1500000

private theorem localPartEq (x y : ℕ) :
    part95 x y 1 * Nat.gcd x y = x := by
  unfold part95
  rw [pow_one]
  exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

private theorem localPartDvd (x y : ℕ) : part95 x y 1 ∣ x :=
  ⟨_,(localPartEq x y).symm⟩

private theorem scalarCollapse (r s t k : ℕ) (h : min r t = min r s) :
    (r - min r ((k+1)*s)) + min (r-min r s) (k*t) = r-min r s := by
  by_cases hs : r ≤ s
  · have hl : s ≤ (k+1)*s := by rw [add_mul,one_mul]; omega
    omega
  have ht : t=s := by omega
  rw [ht,add_mul,one_mul]
  omega

/-- At one arbitrary position, even without the support assumption. -/
theorem localCollapse95 {x y δ : ℕ} (hx : 0<x) (hy : 0<y)
    (hxy : x+δ=y ∨ y+δ=x) (k : ℕ) :
    part95 x y (k+1) * Nat.gcd (part95 x y 1) (δ^k) = part95 x y 1 := by
  rcases Nat.eq_zero_or_pos δ with hz|hd
  · have he : x=y := by omega
    subst y
    have hu : x∣x^(k+1) := dvd_pow_self x (by omega)
    simp [part95, Nat.gcd_eq_left hu, Nat.div_self hx]
  have hg : Nat.gcd x δ = Nat.gcd x y := by
    rcases hxy with e|e
    · rw [←e,Nat.gcd_self_add_right]
    rw [←e,Nat.gcd_add_self_left,Nat.gcd_self_add_left,Nat.gcd_comm]
  have hp := partPos95 hx y 1
  have hq := partPos95 hx y (k+1)
  have hc := Nat.gcd_pos_of_pos_left (δ^k) hp
  apply Nat.eq_of_factorization_eq (by positivity) hp.ne'
  intro p
  have h := congrArg (fun z : ℕ => z.factorization p) hg
  dsimp only at h
  rw [Nat.factorization_gcd hx.ne' hd.ne', Nat.factorization_gcd hx.ne' hy.ne'] at h
  rw [Nat.factorization_mul hq.ne' hc.ne',Nat.factorization_gcd hp.ne' (by positivity)]
  unfold part95
  simp only [Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd hx.ne' (pow_ne_zero _ hy.ne'),Nat.factorization_pow,
    Finsupp.tsub_apply,Finsupp.inf_apply,Finsupp.smul_apply,Finsupp.add_apply,
    smul_eq_mul,one_mul]
  exact scalarCollapse _ _ _ _ h

private theorem partAdjacent (x y : ℕ) :
    (part95 x y 1).Coprime (part95 (x+1) (y+1) 1) :=
  Nat.Coprime.of_dvd (localPartDvd _ _) (localPartDvd _ _)
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x))

private theorem fourAtDrop {x y : ℕ} (hp : 2∣x → 2∣y)
    (hd : 2∣part95 x y 1) : 4∣x := by
  have hx := hd.trans (localPartDvd x y)
  have hg := Nat.dvd_gcd hx (hp hx)
  have he := mul_dvd_mul hd hg
  rw [localPartEq] at he
  exact he

private theorem partEndpoints {x y : ℕ} (hp : 2∣x ↔ 2∣y) :
    (part95 x y 1).Coprime (part95 (x+2) (y+2) 1) := by
  apply Nat.coprime_of_dvd
  intro p hpr h1 h2
  have hd := (Nat.dvd_add_right (h1.trans (localPartDvd x y))).mp
    (h2.trans (localPartDvd (x+2) (y+2)))
  have he := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp hd
  subst p
  have hu := fourAtDrop hp.mp h1
  have hv := fourAtDrop (by omega : 2∣x+2 → 2∣y+2) h2
  omega

/-- The product of reduced denominators determines every tail in the
    same direction. Reversing the arguments gives the numerator version. -/
theorem collapse95 {x y δ : ℕ} (hx : 0<x) (hy : 0<y)
    (hxy : x+δ=y ∨ y+δ=x) (hp : 2∣x ↔ 2∣y) (k : ℕ) :
    tail95 x y (k+1) * Nat.gcd (tail95 x y 1) (δ^k) = tail95 x y 1 := by
  have h01 := partAdjacent x y
  have h02 := partEndpoints hp
  have h12 := partAdjacent (x+1) (y+1)
  have h012 := h02.mul_left h12
  have localEq (i : ℕ) := localCollapse95 (x:=x+i) (y:=y+i) (δ:=δ)
    (by omega) (by omega) (by omega) k
  unfold tail95
  rw [Nat.gcd_comm _ (δ^k), h012.gcd_mul, h01.gcd_mul]
  rw [Nat.gcd_comm (δ^k) (part95 x y 1), Nat.gcd_comm (δ^k) (part95 (x+1) (y+1) 1),
      Nat.gcd_comm (δ^k) (part95 (x+2) (y+2) 1)]
  let f (i : ℕ) := part95 (x+i) (y+i) (k+1) *
      Nat.gcd (part95 (x+i) (y+i) 1) (δ^k)
  calc
    _ = f 0 * f 1 * f 2 := by unfold f; simp only [add_zero]; ring
    _ = _ := by unfold f; rw [localEq,localEq,localEq]; rfl

end Stage95
#print axioms Stage95.collapse95
