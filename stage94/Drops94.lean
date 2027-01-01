import PairRise94

/-! Downward changes below the square. No finite computation is used here. -/
namespace Stage94
set_option maxHeartbeats 1500000

private theorem leftPair {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hy : (y+1) ≤ (x+1)^2)
    (hs : ∀ p : ℕ, p.Prime → (p∣x+2 ↔ p∣y+2))
    (d0 : x ∣ y-x) (d1 : x+1 ∣ y-x) : False := by
  have hc : x.Coprime (x+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)
  have hlo := Nat.le_of_dvd (by omega : 0<y-x) (hc.mul_dvd_of_dvd_of_dvd d0 d1)
  have he : y = x*(x+2) := by
    have hg : x*(x+1)+x ≤ y := by omega
    nlinarith
  have hprime (p : ℕ) (hp : p.Prime) (hd : p∣y+2) : p=2 := by
    have hd' := (hs p hp).mpr hd
    rw [he] at hd
    have h2 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hd' x)).mp hd
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : y+2≠1)
  have h2 := hprime p hp hd
  subst p
  have h2x := (hs 2 hp).mpr hd
  have h4 : 4∣y := by
    rw [he]
    exact mul_dvd_mul (by omega : 2∣x) h2x
  obtain ⟨m,hm⟩ := hd
  obtain ⟨q,hq,hqm⟩ := Nat.exists_prime_and_dvd (by omega : m≠1)
  have hq2 := hprime q hq (hqm.trans ⟨2,by omega⟩)
  subst q
  omega

private theorem endPair {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hy : (y+1) ≤ (x+1)^2)
    (hs : ∀ p : ℕ, p.Prime → (p∣x+1 ↔ p∣y+1))
    (d0 : x ∣ y-x) (d2 : x+2 ∣ y-x) : False := by
  have hg : x.gcd (x+2) ∣ 2 :=
    (Nat.dvd_add_right (Nat.gcd_dvd_left x (x+2))).mp (Nat.gcd_dvd_right _ _)
  have h : x*(x+2) ∣ 2*(y-x) := by
    rw [←Nat.gcd_mul_lcm]
    exact mul_dvd_mul hg (Nat.lcm_dvd d0 d2)
  have hu : 2*(y-x) < 2*(x*(x+2)) := by
    have he : y-x+x = y := by omega
    nlinarith
  have he := Nat.eq_of_dvd_of_lt_two_mul (by omega) h hu
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : x+1≠1)
  have hd' := Nat.dvd_sub ((hs p hp).mp hd) hd
  rw [show y+1-(x+1)=y-x by omega] at hd'
  have hu' := dvd_mul_of_dvd_right hd' 2
  rw [he] at hu'
  have h1 : p ∣ 1 := by
    rcases hp.dvd_mul.mp hu' with H|H
    · exact (Nat.dvd_add_right H).mp hd
    exact (Nat.dvd_add_right hd).mp H
  exact hp.ne_one (Nat.dvd_one.mp h1)

private theorem rightPair {x y : ℕ} (hxy : x < y) (hy : (y+1) ≤ (x+1)^2)
    (d1 : x+1 ∣ y-x) (d2 : x+2 ∣ y-x) : False := by
  have hc : (x+1).Coprime (x+2) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (x+1))
  have hlo := Nat.le_of_dvd (by omega : 0<y-x) (hc.mul_dvd_of_dvd_of_dvd d1 d2)
  have he : y-x+x = y := by omega
  nlinarith

/-- Equality of the upper center with the square of the lower one is impossible. -/
theorem notSquare94 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    y+1 ≠ (x+1)^2 := by
  intro hy
  have hd : y-x = x*(x+1) := by
    have he : y-x+x=y := by omega
    nlinarith
  exact leftPair hx hxy hy.le (hs 2 (by decide)) (hd.symm ▸ Nat.dvd_mul_right _ _)
    (hd.symm ▸ Nat.dvd_mul_left _ _)

/-- Even after ignoring any single site, some earlier multiplicity drops. -/
theorem anotherDrop94 {x y : ℕ} (hx : 0<x) (hxy : x<y) (hy : y+1 ≤ (x+1)^2)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) (k : ℕ) :
    ∃ i p : ℕ, i≤2 ∧ i≠k ∧ p.Prime ∧ p ∣ x+i ∧
      (y+i).factorization p < (x+i).factorization p := by
  by_contra hn
  have lower (i : ℕ) (hi : i≤2) (hk : i≠k) : x+i∣y-x := by
    have d : x+i ∣ y+i := by
      apply (Nat.factorization_le_iff_dvd (by omega) (by omega)).mp
      intro p
      by_contra! h
      have hp : p.Prime := by
        by_contra np
        rw [Nat.factorization_eq_zero_of_not_prime (x+i) np] at h
        omega
      exact hn ⟨i,p,hi,hk,hp,Nat.dvd_of_factorization_pos (by omega),h⟩
    rw [show y-x=y+i-(x+i) by omega]
    exact Nat.dvd_sub d (dvd_refl _)
  rcases (show k=0 ∨ k=1 ∨ 2≤k by omega) with h|h|h
  · exact rightPair hxy hy (lower 1 (by decide) (by omega)) (lower 2 (by decide) (by omega))
  · exact endPair hx hxy hy (hs 1 (by decide)) (lower 0 (by decide) (by omega))
      (lower 2 (by decide) (by omega))
  exact leftPair hx hxy hy (hs 2 (by decide)) (lower 0 (by decide) (by omega))
    (lower 1 (by decide) (by omega))

/-- The dropped primes are distinct since p² divides the lower entry at each site. -/
theorem twoDrops94 {x y : ℕ} (hx : 0<x) (hxy : x<y) (hy : y+1 ≤ (x+1)^2)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i j p q : ℕ, i≤2 ∧ j≤2 ∧ i≠j ∧ p≠q ∧ p.Prime ∧ q.Prime ∧
      p ∣ x+i ∧ q ∣ x+j ∧ (y+i).factorization p < (x+i).factorization p ∧
      (y+j).factorization q < (x+j).factorization q := by
  obtain ⟨i,p,hi,_,hp,hd,hr⟩ := anotherDrop94 hx hxy hy hs 3
  obtain ⟨j,q,hj,hji,hq,he,ht⟩ := anotherDrop94 hx hxy hy hs i
  refine ⟨i,j,p,q,hi,hj,Ne.symm hji,?_,hp,hq,hd,he,hr,ht⟩
  intro hpq
  subst q
  have ha := hp.factorization_pos_of_dvd (by omega : y+i ≠ 0) ((hs i hi p hp).mp hd)
  have hb := hp.factorization_pos_of_dvd (by omega : y+j ≠ 0) ((hs j hj p hp).mp he)
  have u := (hp.pow_dvd_iff_le_factorization (by omega : x+i ≠ 0)).mpr (by omega : 2 ≤ (x+i).factorization p)
  have v := (hp.pow_dvd_iff_le_factorization (by omega : x+j ≠ 0)).mpr (by omega : 2 ≤ (x+j).factorization p)
  have l := Nat.pow_le_pow_left hp.two_le 2
  rcases lt_or_gt_of_ne hji with H|H
  · have := Nat.le_of_dvd (by omega : 0 < x+i-(x+j)) (Nat.dvd_sub u v)
    omega
  · have := Nat.le_of_dvd (by omega : 0 < x+j-(x+i)) (Nat.dvd_sub v u)
    omega

/-- The common site is forced by two increases and two decreases in a triple. -/
theorem mixed94 {x y : ℕ} (hx : 320 ≤ x) (hxy : x<y)
    (hl : 320*(x+1)^5 ≤ (y+1)^3) (hu : y+1 ≤ (x+1)^2)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i p q : ℕ, i≤2 ∧ p≠q ∧ p.Prime ∧ q.Prime ∧ p∣x+i ∧ q∣x+i ∧
      3*(x+i).factorization p < (y+i).factorization p ∧
      (y+i).factorization q < (x+i).factorization q := by
  obtain ⟨i,j,p,r,hi,hj,hij,_,hp,hr,dp,dr,ap,ar⟩ := twoRises94 hx hxy hl hs
  obtain ⟨t,q,ht,hne,hq,dq,aq⟩ := anotherDrop94 (by omega) hxy hu hs (3-(i+j))
  rcases (show t=i ∨ t=j by omega) with rfl|rfl
  · refine ⟨t,p,q,ht,?_,hp,hq,dp,dq,ap,aq⟩
    rintro rfl
    omega
  refine ⟨t,r,q,ht,?_,hr,hq,dr,dq,ar,aq⟩
  rintro rfl
  omega

end Stage94
#print axioms Stage94.notSquare94
#print axioms Stage94.anotherDrop94
#print axioms Stage94.twoDrops94
#print axioms Stage94.mixed94
