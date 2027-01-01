import Abc95
import Gap95
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.Ring

/-! Mixed quadratic reciprocity for matching triples. -/
namespace Stage96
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

private def character1 (u : ℕ) : ℤ := if u%4=1 then 1 else -1
private def character2 (u : ℕ) : ℤ := if u%8=1 ∨ u%8=7 then 1 else -1
private def character3 (u : ℕ) : ℤ := if u%8=1 ∨ u%8=3 then 1 else -1

private theorem chr1 {u : ℕ} (h : u%2=1) : J(-1 | u) = character1 u := by
  rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr h),ZMod.χ₄_nat_eq_if_mod_four,
      if_neg (by omega : u%2≠0)]
  rfl
private theorem chr2 {u : ℕ} (h : u%2=1) : J(2 | u) = character2 u := by
  rw [jacobiSym.at_two (Nat.odd_iff.mpr h),ZMod.χ₈_nat_eq_if_mod_eight,
      if_neg (by omega : u%2≠0)]
  rfl
private theorem chr3 {u : ℕ} (h : u%2=1) : J(-2 | u) = character3 u := by
  rw [jacobiSym.at_neg_two (Nat.odd_iff.mpr h),ZMod.χ₈'_nat_eq_if_mod_eight,
      if_neg (by omega : u%2≠0)]
  rfl

private def test (u v : ℕ) : Prop :=
  if u%2=1 then
    character3 (v+2) =
      (if u%4=3 ∧ (v+2)%4=3 then -character2 u else character2 u)
  else if u%4=2 then
    character1 (v+1) = character2 (v+1) *
      (if (u/2)%4=3 ∧ (v+1)%4=3 then -1 else 1)
  else
    1 = character2 (v+1) *
      (if ((u+2)/2)%4=3 ∧ (v+1)%4=3 then -character1 ((u+2)/2) else character1 ((u+2)/2))

private instance (u v : ℕ) : Decidable (test u v) := by unfold test; infer_instance

private theorem table : ∀ u v : Fin 8, u.val%2=v.val%2 → test u.val v.val → test v.val u.val →
    u.val=v.val ∨ (u.val=0 ∧ v.val=6) ∨ (u.val=6 ∧ v.val=0) := by decide

private theorem testMod (x y : ℕ) : test (x%8) (y%8) = test x y := by
  unfold test character1 character2 character3
  rw [show x%8%2=x%2 by omega,show x%8%4=x%4 by omega,show x%8%8=x%8 by omega,
      show (y%8+2)%4=(y+2)%4 by omega,show (y%8+2)%8=(y+2)%8 by omega,
      show (y%8+1)%4=(y+1)%4 by omega,show (y%8+1)%8=(y+1)%8 by omega,
      show x%8/2%4=x/2%4 by omega,show (x%8+2)/2%4=(x+2)/2%4 by omega]

private theorem mixedTest {x y : ℕ} (h : x%2=y%2)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    test x y := by
  unfold test
  split
  next hx =>
    have hy : (y+2)%2=1 := by omega
    have H := mixed hs (i:=0) (j:=2) (s:=1) (by decide) (by decide) hx hy (by omega) rfl
    simpa only [Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_sub,sub_zero,
      jacobiSym.one_left,one_mul,chr2 hx,chr3 hy] using H
  next hx =>
    have hy : (y+1)%2=1 := by omega
    split
    next hx' =>
      have ha : x/2%2=1 := by omega
      have H := mixed hs (i:=0) (j:=1) (s:=2) (by decide) (by decide) ha hy (by omega) rfl
      simpa only [Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_sub,sub_zero,
        jacobiSym.one_left,chr1 hy,chr2 hy] using H
    next hx' =>
      have ha : (x+2)/2%2=1 := by omega
      have H := mixed hs (i:=2) (j:=1) (s:=2) (by decide) (by decide) ha hy (by omega) rfl
      simpa only [Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,show (2:ℤ)-1=1 by decide,
        show (1:ℤ)-2= -1 by decide,jacobiSym.one_left,chr1 ha,chr2 hy] using H

/-- All pairs agree modulo eight, except possibly the two ordered pairs
of residues 0 and 6.  In particular the difference never has order two at 2. -/
theorem residues96 {x y : ℕ}
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    x%8=y%8 ∨ (x%8=0 ∧ y%8=6) ∨ (x%8=6 ∧ y%8=0) := by
  have he := hs 0 (by decide) 2 Nat.prime_two
  have h : x%2=y%2 := by omega
  have h1 := mixedTest h hs
  have h2 := mixedTest h.symm (fun i hi p hp => (hs i hi p hp).symm)
  rw [←testMod] at h1 h2
  exact table ⟨x%8,by omega⟩ ⟨y%8,by omega⟩
    (by change x%8%2=y%8%2; omega) h1 h2

open Stage95

private theorem radFactor {y p : ℕ} (hy : 0<y) (hp : p.Prime)
    (hd : p ∣ block95 y) : p ∣ upperRad95 y :=
  Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr
    ⟨hp,hd,by unfold block95; positivity⟩ : p ∈ (block95 y).primeFactors)

theorem upperRadMod96 {y : ℕ} (hy : 0<y) : upperRad95 y % 4 = 2 := by
  let s := (block95 y).primeFactors
  have he : 2 ∣ block95 y := by
    unfold block95
    rcases (show 2∣y ∨ 2∣y+1 by omega) with h|h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
  have ht : 2 ∈ s := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,he,by unfold block95; positivity⟩
  have hn : ¬2 ∣ ∏ p ∈ s.erase 2, p := by
    intro hd
    obtain ⟨p,hp,h⟩ := (Nat.prime_two.prime.dvd_finset_prod_iff id).mp hd
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hp
    exact hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two
      (Nat.prime_of_mem_primeFactors hm)).mp h).symm
  change (∏ p ∈ s, p)%4=2
  rw [←Finset.mul_prod_erase s (fun p => p) ht]
  change 2 * (∏ p ∈ s.erase 2, p) % 4 = 2
  omega

/-- An upper radical contains exactly one factor of 2. Thus the
exceptional residue pairs require odd multipliers. -/
theorem multiplierResidue96 {x y m : ℕ} (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i)) :
    (x%8=y%8 ∧ m%4=0) ∨ (x%8=0 ∧ y%8=6 ∧ m%2=1) ∨ (x%8=6 ∧ y%8=0 ∧ m%2=1) := by
  have hr := upperRadMod96 (show 0<y by omega)
  have he := residues96 hs
  have h := congrArg (· % 8) hm
  dsimp only at h
  rw [Nat.mul_mod] at h
  rcases (show upperRad95 y % 8 = 2 ∨ upperRad95 y % 8 = 6 by omega)
    with hh|hh <;> rw [hh] at h <;> omega

/-- Failure of the residue test guarantees a prime of the reduced
denominator product outside the difference. Only the upper radical is given. -/
theorem residueMissing96 {x y m : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hbad : ¬ ((x%8=y%8 ∧ m%4=0) ∨ (x%8=0 ∧ y%8=6 ∧ m%2=1) ∨
      (x%8=6 ∧ y%8=0 ∧ m%2=1))) :
    ∃ p : ℕ, p.Prime ∧ p ∣ tail95 x y 1 ∧ ¬ p ∣ y-x := by
  by_contra hn
  apply hbad
  apply multiplierResidue96 hxy hm
  intro i hi p hp
  have he : y+i=x+i+(y-x) := by omega
  constructor
  · intro hd
    have hu : p ∣ part95 (x+i) (y+i) 1 * Nat.gcd (x+i) (y+i) := by
      unfold part95
      rw [pow_one,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
      exact hd
    rcases hp.dvd_mul.mp hu with h|h
    · have ht : p ∣ tail95 x y 1 := by
        unfold tail95
        rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _
        exact dvd_mul_of_dvd_right h _
      have hgap : p ∣ y-x := by by_contra he'; exact hn ⟨p,hp,ht,he'⟩
      rw [he]
      exact dvd_add hd hgap
    exact h.trans (Nat.gcd_dvd_right _ _)
  · intro hd
    have hu : p ∣ block95 y := by
      unfold block95
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
      exact dvd_mul_of_dvd_right hd _
    have hgap : p ∣ y-x := by
      rw [hm]
      exact dvd_mul_of_dvd_right (radFactor (hx.trans hxy) hp hu) _
    exact (Nat.dvd_add_left hgap).mp (he ▸ hd)

end Stage96
