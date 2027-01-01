import PairDirection98

/-! Explicit directions for a prime congruent to 7 modulo 8
when odd changes at odd primes are confined to one slot. -/
namespace Stage98
open Stage95 Stage96 Stage97
open scoped NumberTheorySymbols
set_option maxHeartbeats 1500000

def orientation98 (i : ℕ) : ℤ := if i=1 then -1 else 1

/-- If p = 7 mod 8 changes in a quiet slot i, then one specific direction
(depending only on i and the character of t) forces opposite odd changes at k. -/
theorem signedSeven98 {x y m i j k p : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hi : i≤2) (hj : j≤2) (hk : k≤2) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hqi : ¬oddChange97 x y i) (hqj : ¬oddChange97 x y j)
    (hp : p.Prime) (h7 : p%8=7) (hd : p∣x+i) (hg : p∣y-x)
    (hdir : ((x+i).factorization p < (y+i).factorization p ∧
              J(reducedStep96 x y m | p) = orientation98 i) ∨
            ((y+i).factorization p < (x+i).factorization p ∧
              J(reducedStep96 x y m | p) = -orientation98 i)) :
    opposite98 x y k p := by
  have h2 : J(2 | p)=1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_eq_if_mod_eight,
        if_neg (by omega : p%2≠0)]
    simp [h7]
  have h1 : J(-1 | p)= -1 := by
    rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),ZMod.χ₄_nat_eq_if_mod_four,
        if_neg (by omega : p%2≠0)]
    simp [show p%4=3 by omega]
  have he : J(edge96 x | p)=1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_right x 2) with h|h <;>
      simp [edge96,h,h2]
  have ho : J(((j:ℤ)-i)*((k:ℤ)-i) | p) = orientation98 i := by
    rcases (show i=0 ∧ j=1 ∧ k=2 ∨ i=0 ∧ j=2 ∧ k=1 ∨ i=1 ∧ j=0 ∧ k=2 ∨
      i=1 ∧ j=2 ∧ k=0 ∨ i=2 ∧ j=0 ∧ k=1 ∨ i=2 ∧ j=1 ∧ k=0 by omega) with
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
        norm_num [orientation98,h2,h1]
  have hs : orientation98 i * orientation98 i = 1 := by
    unfold orientation98
    split <;> norm_num
  apply signedDirection98 hx hxy hm hi hj hk hij hik hjk hqi hqj hp (by omega) hd hg
  rw [jacobiSym.mul_left] at ho
  simp only [Nat.cast_mul,jacobiSym.mul_left,dyadic98,h2,one_pow,mul_one,he,one_mul,h1]
  rcases hdir with ⟨hv,ht⟩|⟨hv,ht⟩
  · left
    refine ⟨hv,?_⟩
    rw [ht,mul_assoc (orientation98 i),ho,hs,one_mul]
  · right
    refine ⟨hv,?_⟩
    rw [ht,mul_assoc (-orientation98 i),ho,neg_mul,hs]

end Stage98
