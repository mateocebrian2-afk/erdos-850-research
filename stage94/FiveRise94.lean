import Five94
namespace Stage94
open Stage90 Stage91
set_option maxHeartbeats 1500000

/-- Without any global hypothesis on multiplicities, total excess 5
    forces a rise at 5 from 1 to 6 or from 2 to 11. -/
theorem fiveRise94 {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (he : excess90 x y = 5) :
    ∃ i : ℕ, i ≤ 2 ∧
      (((x+i).factorization 5 = 1 ∧ (y+i).factorization 5 = 6) ∨
       ((x+i).factorization 5 = 2 ∧ (y+i).factorization 5 = 11)) := by
  have hh : ∃ i : ℕ, i ≤ 2 ∧ ∃ p : ℕ, p.Prime ∧
      16*(x+i).factorization p < 3*(y+i).factorization p := by
    by_contra! h
    exact five94 hx hxy hY hs h he
  obtain ⟨i,hi,p,hp,h⟩ := hh
  have hx' : 0 < x+i := by omega
  have hy' : 0 < y+i := by omega
  have hd : p ∣ upperPart90 (x+i) (y+i) := (primeExcess91 hp hx' hy').mpr (by omega)
  have he' : upperPart90 (x+i) (y+i) ∣ 5 := by
    rw [←he]
    unfold excess90
    rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
    · exact dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)
  have h5 : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp (hd.trans he')
  subst p
  have hpos := hp.factorization_pos_of_dvd hx'.ne'
    ((hs i hi 5 hp).mpr (hd.trans (upperDvd91 _ _)))
  have ht : (upperPart90 (x+i) (y+i)).factorization 5 = 1 := by
    rw [Nat.dvd_antisymm he' hd,hp.factorization_self]
  unfold upperPart90 at ht
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd hy'.ne' (by positivity),Nat.factorization_pow] at ht
  simp only [Finsupp.tsub_apply,Finsupp.smul_apply,Finsupp.inf_apply,smul_eq_mul] at ht
  exact ⟨i,hi,by omega⟩

end Stage94
#print axioms Stage94.fiveRise94
