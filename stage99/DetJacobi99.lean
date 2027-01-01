import RankOdd99
import Residue96

/-! Quadratic reciprocity between an entire odd part and the other center.
The exceptional start classes force both left odd parts to be 3 mod 4
and both right odd parts to be 1 mod 4. -/
namespace Stage99
open Stage98
open scoped NumberTheorySymbols
set_option maxHeartbeats 1500000

private theorem slotSymbol {n x i j : ℕ} (hn : Odd n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ x+j) :
    J(↑(x+i:ℕ) | n) = J((i:ℤ)-j | n) := by
  have hn' : ∀ p ∈ n.primeFactorsList, p ≠ 0 :=
    fun p hp => (Nat.prime_of_mem_primeFactorsList hp).ne_zero
  rw [←Nat.prod_primeFactorsList hn.pos.ne',jacobiSym.list_prod_right hn',
    jacobiSym.list_prod_right hn']
  congr 1
  apply List.map_congr_left
  intro p hp
  apply jacobiSym.mod_left'
  change (↑(x+i:ℕ):ℤ) ≡ (i:ℤ)-j [ZMOD p]
  rw [Int.modEq_iff_dvd,show (i:ℤ)-j-↑(x+i:ℕ) = -(↑(x+j:ℕ):ℤ) by push_cast; ring]
  exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr
    (h p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)))

private theorem mixed {x y i j s a b : ℕ}
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (hi : i ≤ 2) (hj : j ≤ 2) (ha : a%2=1) (hb : b%2=1)
    (ea : x+i=s*a) (eb : y+j=b) :
    J((i:ℤ)-j | b) = J(s | b) *
      (if a%4=3 ∧ b%4=3 then -J((j:ℤ)-i | a) else J((j:ℤ)-i | a)) := by
  have h1 := slotSymbol (i:=i) (j:=j) (x:=x) (Nat.odd_iff.mpr hb)
    (fun p hp hd => (hs j hj p hp).mpr (eb.symm ▸ hd))
  have h2 := slotSymbol (i:=j) (j:=i) (x:=y) (Nat.odd_iff.mpr ha)
    (fun p hp hd => (hs i hi p hp).mp (by rw [ea]; exact dvd_mul_of_dvd_right hd _))
  rw [←h1,←h2,eb,jacobiSym.quadratic_reciprocity_if ha hb,ea,Nat.cast_mul,jacobiSym.mul_left]

private theorem splitLeft {x y : ℕ} (hy : 0<y) (hx : x%8=6)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) :
    oddPart99 y % 4=3 := by
  have ha : oddPart99 y % 2=1 := by have := oddIsOdd99 hy; omega
  have hb : (x+1)%2=1 := by omega
  have hh := mixed (x:=y) (y:=x) (i:=0) (j:=1) (s:=2^y.factorization 2)
    (fun i hi p hp => (hs i hi p hp).symm) (by decide) (by decide) ha hb
    (oddFactor99 y).symm rfl
  have h2 : J(2 | x+1)=1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr hb), ZMod.χ₈_nat_eq_if_mod_eight,
        if_neg (by omega : (x+1)%2≠0)]
    simp [show (x+1)%8=7 by omega]
  have h1 : J(-1 | x+1) = -1 := by
    rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr hb), ZMod.χ₄_nat_eq_if_mod_four,
        if_neg (by omega : (x+1)%2≠0)]
    simp [show (x+1)%4=3 by omega]
  by_contra hn
  simp [hn,jacobiSym.pow_left,h2,h1] at hh

private theorem splitRight {x y : ℕ} (hx : x%8=0)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) :
    oddPart99 (y+2) % 4=1 := by
  have ha : oddPart99 (y+2) % 2=1 := by
    have := oddIsOdd99 (show 0<y+2 by omega); omega
  have hb : (x+1)%2=1 := by omega
  have hh := mixed (x:=y) (y:=x) (i:=2) (j:=1) (s:=2^(y+2).factorization 2)
    (fun i hi p hp => (hs i hi p hp).symm) (by decide) (by decide) ha hb
    (oddFactor99 (y+2)).symm rfl
  have h2 : J(2 | x+1)=1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr hb), ZMod.χ₈_nat_eq_if_mod_eight,
        if_neg (by omega : (x+1)%2≠0)]
    simp [show (x+1)%8=1 by omega]
  by_contra hn
  have h1 : J(-1 | oddPart99 (y+2)) = -1 := by
    rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr ha),ZMod.χ₄_nat_eq_if_mod_four,
      if_neg (by omega : oddPart99 (y+2)%2≠0)]
    simp [show oddPart99 (y+2)%4=3 by omega]
  simp [show (x+1)%4=1 by omega,jacobiSym.pow_left,h2,h1] at hh

theorem flipCharacters99 {x y : ℕ} (hx : 0<x) (hy : 0<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (hf : (x%8=6 ∧ y%8=0) ∨ (x%8=0 ∧ y%8=6)) :
    oddPart99 x%4=3 ∧ oddPart99 y%4=3 ∧
    oddPart99 (x+2)%4=1 ∧ oddPart99 (y+2)%4=1 := by
  have hr : ∀ i : ℕ, i≤2 → same98 (y+i) (x+i) :=
    fun i hi p hp => (hs i hi p hp).symm
  have refl (z : ℕ) : ∀ i : ℕ, i≤2 → same98 (z+i) (z+i) :=
    fun _ _ _ _ => Iff.rfl
  rcases hf with ⟨hl,hu⟩|⟨hl,hu⟩
  · exact ⟨splitLeft hx hl (refl _),splitLeft hy hl hs,
           splitRight hu hr,splitRight hu (refl _)⟩
  exact ⟨splitLeft hx hu hr,splitLeft hy hu (refl _),
         splitRight hl (refl _),splitRight hl hs⟩

end Stage99
