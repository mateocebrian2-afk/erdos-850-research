import PairDirection97
import Cube96

/-! First multiplier. Either odd changes at odd primes occur in the
center and at an endpoint, or the center admits a specific even exponent. -/
namespace Stage97
open Stage95 Stage96
set_option maxHeartbeats 1500000

/-- The gap is squarefree. An increasing exponent at the center therefore
starts at one, and an odd increase terminates at a positive even exponent. -/
theorem firstRise97 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=upperRad95 y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (h0 : ¬oddChange97 x y 0) (h2 : ¬oddChange97 x y 2) :
    ∃ p : ℕ, p.Prime ∧ p%8=7 ∧ (x+1).factorization p=1 ∧
      2≤(y+1).factorization p ∧ (y+1).factorization p%2=0 := by
  obtain ⟨p,hp,h7,ha,hb,hv,hd⟩ :=
    centerDirection97 hx hxy (m:=1) (by simpa using hm) hs (by decide) h0 h2
  have ht : reducedStep96 x y 1=1 := by simp [reducedStep96]
  rw [ht] at hd
  have hlt : (x+1).factorization p < (y+1).factorization p := by omega
  have hpow : 1≤(x+1).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega : x+1≠0)).mp (by rwa [pow_one])
  have hg : (y-x).factorization p=1 := by
    rw [hm]
    exact upperVal96 (by omega) hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _)
  have he : (x+1).factorization p=1 := by
    by_contra hn
    have hu := (hp.pow_dvd_iff_le_factorization (show x+1≠0 by omega)).mpr
      (show 2≤(x+1).factorization p by omega)
    have hw := (hp.pow_dvd_iff_le_factorization (show y+1≠0 by omega)).mpr
      (show 2≤(y+1).factorization p by omega)
    have hd' := Nat.dvd_sub hw hu
    rw [show y+1-(x+1)=y-x by omega] at hd'
    have hh := (hp.pow_dvd_iff_le_factorization (show y-x≠0 by omega)).mp hd'
    omega
  rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply] at hv
  exact ⟨p,hp,h7,he,by omega,by omega⟩

/-- At multiplier one, if there is no odd change at an odd endpoint
prime, a single endpoint holds 3 and 5, and a 7 mod 8 prime rises from
exponent one to an even exponent at the center. -/
theorem firstSplit97 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=upperRad95 y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    oddChange97 x y 1 ∧
      ((oddChange97 x y 0 ∨ oddChange97 x y 2) ∨
       ((15∣x ∨ 15∣x+2) ∧ ∃ p : ℕ, p.Prime ∧ p%8=7 ∧ (x+1).factorization p=1 ∧
         2≤(y+1).factorization p ∧ (y+1).factorization p%2=0)) := by
  have he : y-x=1*upperRad95 y := by simpa using hm
  refine ⟨centerOdd97 hxy he hs (by decide),?_⟩
  by_cases h : oddChange97 x y 0 ∨ oddChange97 x y 2
  · exact Or.inl h
  obtain ⟨h0,h2⟩ := not_or.mp h
  obtain ⟨i,_,hi,_,_,hne,_,_,_,_,_,hh⟩ := concentration97 hx hxy he hs (k:=1) (by decide)
    (fun u hu hu' => by rcases (show u=0 ∨ u=2 by omega) with rfl|rfl; exact h0; exact h2)
  have h15 := (hh (by decide)).2
  exact Or.inr ⟨by omega,firstRise97 hx hxy hm hs h0 h2⟩

end Stage97
