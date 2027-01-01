import Barrier92
import Count92

namespace Stage92
set_option maxHeartbeats 1500000

/-- At or above the square, if no rise exceeds 90/17, all but at most
    27 primes have multiplicities (17t,90t) at each occurrence. -/
theorem rigidity92 {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hY : (x+1)^2 ≤ y+1)
    (h2 : 2 ∣ y → 2 ∣ x)
    (H : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime →
      17*(y+i).factorization p ≤ 90*(x+i).factorization p) :
    ∃ K : ℕ, 0<K ∧ K<7573500^6 ∧ K.primeFactors.card ≤ 27 ∧
      ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p∣y+i → ¬p∣K →
      ∃ t : ℕ, 0<t ∧ (x+i).factorization p = 17*t ∧ (y+i).factorization p = 90*t := by
  obtain ⟨K,hK,hl,_,h⟩ := budget92 hx hxy hY h2 H
  refine ⟨K,hK,hl,count92 hK hl (fun _ _ d => d),?_⟩
  intro i hi p hp hd hn
  have he := (H i hi p hp).eq_or_lt.resolve_right (mt (h i hi p hp hd) hn)
  have hy := hp.factorization_pos_of_dvd (by omega : y+i ≠ 0) hd
  refine ⟨(x+i).factorization p / 17,?_,?_,?_⟩ <;> omega

/-- With at least 28 primes one of the rises must reach 90/17.
    This result does not assume the size threshold 2^27. -/
theorem many92 {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (hcount : 28 ≤ (y*(y+1)*(y+2)).primeFactors.card) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣x+i ∧
      90*(x+i).factorization p ≤ 17*(y+i).factorization p := by
  by_contra hn
  have Hu (i : ℕ) (hi : i≤2) (p : ℕ) (hp : p.Prime) (hd : p∣y+i) :
      17*(y+i).factorization p < 90*(x+i).factorization p :=
    lt_of_not_ge (fun h => hn ⟨i,p,hi,hp,(hs i hi p hp).mpr hd,h⟩)
  have H (i : ℕ) (hi : i≤2) (p : ℕ) (hp : p.Prime) :
      17*(y+i).factorization p ≤ 90*(x+i).factorization p := by
    by_cases h : p∣y+i
    · exact (Hu i hi p hp h).le
    rw [Nat.factorization_eq_zero_of_not_dvd h]
    simp
  obtain ⟨K,hK,hl,_,h⟩ := budget92 hx hxy hY ((hs 0 (by decide) 2 Nat.prime_two).mpr) H
  apply (by omega : ¬ (y*(y+1)*(y+2)).primeFactors.card ≤ 27)
  apply count92 hK hl
  intro p hp hd
  have f (i : ℕ) (hi : i≤2) (d : p∣y+i) := h i hi p hp d (Hu i hi p hp d)
  rcases hp.dvd_mul.mp hd with d|d
  · rcases hp.dvd_mul.mp d with a|a
    · exact f 0 (by decide) a
    exact f 1 (by decide) a
  exact f 2 (by decide) d

end Stage92
#print axioms Stage92.rigidity92
#print axioms Stage92.many92
