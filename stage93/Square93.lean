import Strict92
import Height93
import Four93
import Pair93
import Solo93

namespace Stage93
open Stage90 Stage91
set_option maxHeartbeats 2100000

private theorem local_dvd {x y i : ℕ} (hi : i≤2) :
    upperPart90 (x+i) (y+i) ∣ excess90 x y := by
  unfold excess90
  rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
  · exact Nat.dvd_lcm_left _ _
  · exact dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
  · exact dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)

/-- Every match at or above the square with X ≥ 2^27 has an increase
    of at least 16/3. There is no restriction on the support size. -/
theorem rise93 {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p ∣ x+i ∧
      16*(x+i).factorization p ≤ 3*(y+i).factorization p := by
  by_contra hn
  have H (i : ℕ) (hi : i≤2) (p : ℕ) (hp : p.Prime) (hd : p∣y+i) :
      3*(y+i).factorization p < 16*(x+i).factorization p :=
    lt_of_not_ge (fun h => hn ⟨i,p,hi,hp,(hs i hi p hp).mpr hd,h⟩)
  have ht : y+1 < 2^160 := by
    apply height93 hx hY
    intro i hi p hp
    by_cases hd : p∣y+i
    · exact (H i hi p hp hd).le
    rw [Nat.factorization_eq_zero_of_not_dvd hd]
    simp
  have hx0 : 0 < x := by omega
  have hy : 0 < y := hx0.trans hxy
  have h2 : 2∣y → 2∣x := (hs 0 (by decide) 2 Nat.prime_two).mpr
  obtain ⟨i,p,hi,hp,hd,h⟩ := Stage92.strict92 hx hxy hY hs
  have hS := square93 (by omega : 0<x+i) (by omega : 0<y+i) hp h
    (H i hi p hp ((hs i hi p hp).mp hd))
  have he := Nat.pos_of_dvd_of_pos (upperDvd91 (x+i) (y+i)) (by omega : 0<y+i)
  have h6 : excess90 x y ≠ 6 := by
    intro h6
    have hu := local_dvd (x:=x) (y:=y) hi
    rw [h6] at hu
    have hle := Nat.le_of_dvd (by decide : 0<6) hu
    rcases hS with a|a|a
    · exact (by decide : ¬ 4∣6) (a.trans hu)
    · exact (by decide : ¬ 9∣6) (a.trans hu)
    omega
  have hi' := pair93 hx0 hxy hY ht h2 H h6 i hi (by omega)
  rw [hi'] at hS
  have hm := upperSquare91 hx0 hxy hY h2
  have h4 := four93 (by omega : 0<x+i) (by omega : 0<y+i) hi' (by omega) hS (H i hi)
  exact solo93 hx hxy hY hs rfl ⟨i,hi,hi',h4⟩

/-- In particular the 90/17 barrier is crossed throughout the square region. -/
theorem above90 {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p ∣ x+i ∧
      90*(x+i).factorization p < 17*(y+i).factorization p := by
  obtain ⟨i,p,hi,hp,hd,h⟩ := rise93 hx hxy hY hs
  have := hp.factorization_pos_of_dvd (by omega : x+i ≠ 0) hd
  exact ⟨i,p,hi,hp,hd,by omega⟩

end Stage93
#print axioms Stage93.rise93
#print axioms Stage93.above90
