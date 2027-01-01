import Jacobi97

/-! Sufficient tests using only the upper entry and the reduced gap. -/
namespace Stage97
open Stage95 Stage96
open scoped NumberTheorySymbols
set_option maxHeartbeats 1500000

/-- A character separating one active prime from every other active prime. -/
def separated97 (a b q : ℕ) : Prop :=
  ∃ (G : Type) (_ : CommMonoid G) (χ : ℕ →* G), character97 a b χ ∧
    χ q ≠ 1 ∧ ∀ r : ℕ, active97 a b r → r ≠ q → χ r = 1

/-- Jacobi rows may be combined by using a composite divisor of the reduced gap. -/
theorem jacobiTest97 {a b q n : ℕ} (hn : n ∣ modulus97 a b)
    (ht : J(q | n) = -1) (hs : ∀ r : ℕ, active97 a b r → r ≠ q → J(r | n) = 1) :
    separated97 a b q := by
  let χ : ℕ →* ℤ := {
    toFun := fun z => J(z | n)
    map_one' := by simp
    map_mul' := fun u v => by rw [Nat.cast_mul,jacobiSym.mul_left]
  }
  refine ⟨ℤ,inferInstance,χ,⟨?_,?_⟩,?_,hs⟩
  · intro u v huv
    exact jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (huv.of_dvd hn))
  · intro r hr
    change J(r | n) ^ 2 = 1
    apply jacobiSym.sq_one
    rw [Int.gcd_natCast_natCast]
    exact (hr.1.coprime_iff_not_dvd.mpr (fun h => hr.2.2 (h.trans hn))).gcd_eq_one
  change J(q | n) ≠ 1
  rw [ht]
  decide

/-- A lifted order test can work even when every Jacobi row is trivial.
    All congruences are modulo a single divisor of the reduced gap. -/
theorem powerTest97 {a b q n k : ℕ} (hn : n ∣ modulus97 a b)
    (ht : ¬ q^k ≡ 1 [MOD n]) (ht2 : (q^k)^2 ≡ 1 [MOD n])
    (hs : ∀ r : ℕ, active97 a b r → r ≠ q → r^k ≡ 1 [MOD n]) :
    separated97 a b q := by
  let χ : ℕ →* ZMod n := {
    toFun := fun z => (z:ZMod n)^k
    map_one' := by simp
    map_mul' := fun u v => by rw [Nat.cast_mul,mul_pow]
  }
  have yes (z : ℕ) : z^k ≡ 1 [MOD n] ↔ χ z = 1 := by
    change z^k ≡ 1 [MOD n] ↔ (z:ZMod n)^k = 1
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
  refine ⟨ZMod n,inferInstance,χ,⟨?_,?_⟩,mt (yes q).mpr ht,
    fun r hr hne => (yes r).mp (hs r hr hne)⟩
  · intro u v huv
    change (u:ZMod n)^k = (v:ZMod n)^k
    exact congrArg (· ^ k) (by rw [ZMod.natCast_eq_natCast_iff]; exact huv.of_dvd hn)
  intro r hr
  by_cases he : r=q
  · subst r
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow,Nat.cast_one] at ht2
    exact ht2
  rw [(yes r).mp (hs r hr he),one_pow]

/-- Every separated prime has even change under support inclusion. -/
theorem evenChange97 {a b q : ℕ} (ha : 0<a) (hab : a<b)
    (hs : ∀ p : ℕ, p.Prime → p∣a → p∣b)
    (hq : q.Prime) (ht : separated97 a b q) :
    (a*b).factorization q % 2 = 0 := by
  obtain ⟨G,inst,χ,hc,hn,hr⟩ := ht
  by_contra h
  obtain ⟨r,hact,hneq,_,ho⟩ := propagate97 ha hab hs hc hq (by omega) hn
  exact ho (hr r hact hneq)

/-- All active columns separated implies a square product at that position. -/
theorem squareSlot97 {a b : ℕ} (ha : 0<a) (hab : a<b)
    (hs : ∀ p : ℕ, p.Prime → p∣a → p∣b)
    (ht : ∀ q : ℕ, active97 a b q → separated97 a b q) : IsSquare (a*b) := by
  obtain ⟨w,t,hw,ht',he,hsf⟩ := Nat.sq_mul_squarefree_of_pos (Nat.mul_pos ha (ha.trans hab))
  have hone : w=1 := by
    by_contra hn
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
    have hv : (a*b).factorization p % 2 = 1 := by
      rw [←he,Nat.factorization_mul (by positivity) hw.ne',Nat.factorization_pow,
        Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Nat.factorization_eq_one_of_squarefree hsf hp hd]
      omega
    have := evenChange97 ha hab hs hp (ht p (activeOfOdd97 ha hab hs hp hv))
    omega
  exact ⟨t,by rw [←he,hone,mul_one,pow_two]⟩

/-- Two fully separated positions suffice, with no bound on exponents. -/
theorem pairEscape97 {x y i j : ℕ} (hx : 0<x) (hxy : x<y)
    (hr : upperRad95 y ∣ y-x) (hij : i<j) (hj : j≤2)
    (hi' : ∀ q : ℕ, active97 (x+i) (y+i) q → separated97 (x+i) (y+i) q)
    (hj' : ∀ q : ℕ, active97 (x+j) (y+j) q → separated97 (x+j) (y+j) q) :
    ∃ p : ℕ, Escape96 x y p := by
  by_contra hn
  have hs := matchOfNoEscape96 hxy hr hn
  apply distinctClasses96 hx hxy ((upperInclusion95 hxy).mpr hr) i j hij hj
  exact (squareSlot97 (by omega) (by omega) (fun p hp => (hs i (by omega) p hp).mp) hi').mul
    (squareSlot97 (by omega) (by omega) (fun p hp => (hs j hj p hp).mp) hj')

/-- Alternatively it suffices to separate just the large columns in all three
    positions. No information on the four small primes is required. -/
theorem largeEscape97 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hr : upperRad95 y ∣ y-x)
    (h : ∀ i : ℕ, i≤2 → ∀ q : ℕ, 11≤q → active97 (x+i) (y+i) q →
      separated97 (x+i) (y+i) q) : ∃ p : ℕ, Escape96 x y p := by
  by_contra hn
  have hs := matchOfNoEscape96 hxy hr hn
  obtain ⟨i,p,hi,hp,h11,ho⟩ := localOdd96 hx hxy ((upperInclusion95 hxy).mpr hr)
    (fun j hj q hq _ => hs j hj q hq)
  have he (r : ℕ) (hpr : r.Prime) := (hs i hi r hpr).mp
  have ha := activeOfOdd97 (by omega) (by omega) he hp ho
  have := evenChange97 (by omega) (by omega) he hp (h i hi p h11 ha)
  omega

end Stage97
