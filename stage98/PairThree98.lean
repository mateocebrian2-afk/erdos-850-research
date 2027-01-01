import PairDirection98

namespace Stage98
open Stage95 Stage96 Stage97
open scoped NumberTheorySymbols
set_option maxHeartbeats 1500000

/-- At a 3 mod 8 prime, either direction suffices when the reduced
upper endpoint has odd dyadic valuation and t is a quadratic residue. -/
theorem signedThree98 {x y m i j p : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y) (he : 2∣x)
    (hi : i=0 ∧ j=2 ∨ i=2 ∧ j=0)
    (hqi : ¬oddChange97 x y i) (hqj : ¬oddChange97 x y j)
    (hp : p.Prime) (h3 : p%8=3) (hd : p∣x+i) (hg : p∣y-x)
    (ht : J(reducedStep96 x y m | p) = 1)
    (hv : ((y+i).factorization 2 - (x+i).factorization 2)%2=1)
    (hc : (x+i).factorization p ≠ (y+i).factorization p) : opposite98 x y 1 p := by
  have h2 : J(2 | p)= -1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_eq_if_mod_eight,
        if_neg (by omega : p%2≠0)]
    simp [h3]
  have h1 : J(-1 | p)= -1 := by
    rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),ZMod.χ₄_nat_eq_if_mod_four,
        if_neg (by omega : p%2≠0)]
    simp [show p%4=3 by omega]
  have hh : edge96 x = 2 := Nat.gcd_eq_right he
  have ho : J(((j:ℤ)-i)*((1:ℤ)-i) | p) = -1 := by
    rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [h2]
  rw [jacobiSym.mul_left] at ho
  have hC : J(↑(edge96 x * reducedStep96 x y m : ℕ)*((j:ℤ)-i)*((↑(1:ℕ):ℤ)-i) | p) = 1 := by
    rw [mul_assoc,jacobiSym.mul_left,hh,Nat.cast_mul,jacobiSym.mul_left,
        Nat.cast_ofNat,Nat.cast_one,h2,ht,jacobiSym.mul_left,ho]
    decide
  apply signedDirection98 (i:=i) (j:=j) hx hxy hm (by omega) (by omega) (by decide)
    (by omega) (by omega) (by omega) hqi hqj hp (by omega) hd hg
  rcases lt_or_gt_of_ne hc with hl|hl
  · left
    refine ⟨hl,?_⟩
    rw [jacobiSym.mul_left,hC,h1,dyadic98,
      show (x+i).factorization 2 - (y+i).factorization 2=0 by omega]
    simp
  right
  refine ⟨hl,?_⟩
  rw [hC,dyadic98,hv,h2]
  decide

end Stage98
