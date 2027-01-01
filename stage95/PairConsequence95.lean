import ScaledGap95

/-! Consequences of the three pairwise height estimates. -/
namespace Stage95
set_option maxHeartbeats 1500000

def AllPairs95 (x y : ℕ) : Prop :=
  ∀ i h : ℕ, i+h ≤ 2 → (h=1 ∨ h=2) →
    x < 2^27 * (charge95 (x+i) (y+i) * charge95 (x+i+h) (y+i+h))^8

private theorem quietPart {a b k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (H : ∀ p : ℕ, p.Prime → a.factorization p ≤ k*b.factorization p) :
    part95 a b k = 1 := by
  have hd : a ∣ b^k := by
    apply (Nat.factorization_le_iff_dvd ha.ne' (by positivity)).mp
    rw [Nat.factorization_pow]
    intro p
    simp only [Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p.Prime
    · exact H p hp
    rw [Nat.factorization_eq_zero_of_not_prime a hp]
    exact Nat.zero_le _
  unfold part95
  rw [Nat.gcd_eq_left hd, Nat.div_self ha]

private theorem extremeAway {x y : ℕ} (hx : 2^27 ≤ x) (hxy : x < y)
    (H : AllPairs95 x y) (k : ℕ) :
    ∃ i p : ℕ, i ≤ 2 ∧ i ≠ k ∧ p.Prime ∧
      (2*(y+i).factorization p < (x+i).factorization p ∨
       3*(x+i).factorization p < (y+i).factorization p) := by
  by_contra hn
  have quiet (i : ℕ) (hi : i ≤ 2) (hk : i ≠ k) : charge95 (x+i) (y+i) = 1 := by
    have u := quietPart (a:=x+i) (b:=y+i) (k:=2) (by omega) (by omega)
      (fun p hp => le_of_not_gt (fun h => hn ⟨i,p,hi,hk,hp,Or.inl h⟩))
    have v := quietPart (a:=y+i) (b:=x+i) (k:=3) (by omega) (by omega)
      (fun p hp => le_of_not_gt (fun h => hn ⟨i,p,hi,hk,hp,Or.inr h⟩))
    unfold charge95
    rw [u,v,one_mul]
  have hp : ∃ i h : ℕ, i ≤ 1 ∧ (h=1 ∨ h=2) ∧ i+h ≤ 2 ∧ i ≠ k ∧ i+h ≠ k := by
    rcases (show k=0 ∨ k=1 ∨ 2≤k by omega) with hk|hk|hk
    · exact ⟨1,1,by omega⟩
    · exact ⟨0,2,by omega⟩
    · exact ⟨0,1,by omega⟩
  obtain ⟨i,h,hi,hh,hj,hk,hk'⟩ := hp
  have hlt := H i h hj hh
  rw [add_assoc x i h,add_assoc y i h,quiet i (by omega) hk,quiet (i+h) hj hk',
    one_mul,one_pow,mul_one] at hlt
  exact (not_lt.mpr hx) hlt

/-- Two distinct sites must violate at least one of the exponent caps. -/
theorem twoExtreme95 {x y : ℕ} (hx : 2^27 ≤ x) (hxy : x < y)
    (H : AllPairs95 x y) :
    ∃ i j p q : ℕ, i ≤ 2 ∧ j ≤ 2 ∧ i ≠ j ∧ p.Prime ∧ q.Prime ∧
      (2*(y+i).factorization p < (x+i).factorization p ∨
       3*(x+i).factorization p < (y+i).factorization p) ∧
      (2*(y+j).factorization q < (x+j).factorization q ∨
       3*(x+j).factorization q < (y+j).factorization q) := by
  obtain ⟨i,p,hi,_,hp,hu⟩ := extremeAway hx hxy H 3
  obtain ⟨j,q,hj,hji,hq,hv⟩ := extremeAway hx hxy H i
  exact ⟨i,j,p,q,hi,hj,Ne.symm hji,hp,hq,hu,hv⟩

/-- Multiply the three estimates. Each charge occurs exactly twice. -/
theorem chargeCube95 {x y : ℕ} (H : AllPairs95 x y) :
    x^3 < (2^27)^3 * (tail95 x y 2 * tail95 y x 3)^16 := by
  have h01 := H 0 1 (by decide) (by decide)
  have h02 := H 0 2 (by decide) (by decide)
  have h12 := H 1 1 (by decide) (by decide)
  let c (i : ℕ) := charge95 (x+i) (y+i)
  change x < 2^27*(c 0*c 1)^8 at h01
  change x < 2^27*(c 0*c 2)^8 at h02
  change x < 2^27*(c 1*c 2)^8 at h12
  have h := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h01 h02) h12
  have he : tail95 x y 2 * tail95 y x 3 = c 0*c 1*c 2 := by
    unfold tail95 c charge95
    simp only [add_zero]
    ring
  rw [he]
  calc
    x^3 = x*x*x := by ring
    _ < _ := h
    _ = _ := by ring

#print axioms Stage95.twoExtreme95
#print axioms Stage95.chargeCube95

end Stage95
