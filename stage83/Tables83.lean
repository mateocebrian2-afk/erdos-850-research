import Engine83
import Mathlib.Tactic

namespace Stage83

/-- All terminal exponents are evaluated exactly, independently of the
    number of binary steps. -/
theorem powTabEq83 (l k x n : ℕ) : powTab83 l k x n = x^n%l := by
  induction k generalizing x n with
  | zero => rfl
  | succ k ih =>
    rw [powTab83]
    simp only [ih]
    have hs : (x*x%l)^(n/2)%l = x^(2*(n/2))%l := by
      rw [← Nat.pow_mod, ← pow_two, ← pow_mul]
    rw [hs]
    split
    · rw [show 2*(n/2)=n by omega]
    · rw [Nat.mod_mul_mod, ← pow_succ, show 2*(n/2)+1=n by omega]

private theorem atFn83 {n i : ℕ} (f : Fin n → ℕ) (hi : i<n) :
    at83 (Array.ofFn f) i = f ⟨i,hi⟩ := by
  simp [at83,hi]

private theorem powRem83 {l : ℕ} {x : ZMod l} {m : ℕ} (hx : x^m=1) (n : ℕ) :
    x^(n%m) = x^n := by
  calc
    x^(n%m) = x^(n%m+m*(n/m)) := by rw [pow_add,pow_mul,hx,one_pow,mul_one]
    _ = x^n := by rw [Nat.mod_add_div]

private theorem tableCast83 {l x : ℕ} (hl : l.Prime) (hx : (x:ZMod l)≠0) (n : ℕ) :
    (↑(at83 (table83 l x) (n%(l-1))) : ZMod l) = (x:ZMod l)^n ∧
    at83 (table83 l x) (n%(l-1)) < l := by
  letI : Fact l.Prime := ⟨hl⟩
  have hlt : 0 < l-1 := Nat.sub_pos_of_lt hl.one_lt
  rw [table83, atFn83 _ (Nat.mod_lt _ hlt), powTabEq83]
  refine ⟨?_,Nat.mod_lt _ hl.pos⟩
  rw [ZMod.natCast_mod, Nat.cast_pow]
  exact powRem83 (ZMod.pow_card_sub_one_eq_one hx) n

theorem sizeG83 (A l g : ℕ) : (make83 A l g).G.size = width83 l := by
  simp only [make83,Array.size_ofFn]

variable {A l g : ℕ}

theorem base3_83 (hl : l.Prime) (h5 : 5 ≤ l) (U : ℕ) :
    (↑(at83 (make83 A l g).base3 (U%(l-1))) : ZMod l) = 3^U ∧
    at83 (make83 A l g).base3 (U%(l-1)) < l := by
  have hx : (↑(3:ℕ) : ZMod l) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simpa only [make83,Nat.cast_ofNat] using tableCast83 hl hx U

theorem base2_83 (hl : l.Prime) (h5 : 5 ≤ l) (R : ℕ) :
    (↑(at83 (make83 A l g).base2 (R%(l-1))) : ZMod l) = 2^(6*R) ∧
    at83 (make83 A l g).base2 (R%(l-1)) < l := by
  letI : Fact l.Prime := ⟨hl⟩
  have hx : (↑(2:ℕ) : ZMod l) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hy : (↑(2^6:ℕ) : ZMod l) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ hx
  simpa only [make83,Nat.cast_pow,Nat.cast_ofNat,pow_mul] using tableCast83 hl hy R

theorem x83 {i : ℕ} (hi : i < (make83 A l g).G.size) :
    (↑(at83 (make83 A l g).X i) : ZMod l) =
      (1+2^A*(↑(at83 (make83 A l g).G i):ZMod l))^3 := by
  rw [sizeG83] at hi
  simp only [make83]
  rw [atFn83 _ hi, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem gCast83 {i : ℕ} (hi : i < (make83 A l g).G.size) :
    (↑(at83 (make83 A l g).G i) : ZMod l) = ((g:ZMod l)^6)^i := by
  rw [sizeG83] at hi
  simp only [make83]
  rw [atFn83 _ hi,powTabEq83,ZMod.natCast_mod,Nat.cast_pow,ZMod.natCast_mod,Nat.cast_pow]

theorem g83 {i : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) (hg : g%l ≠ 0)
    (hi : i < (make83 A l g).G.size) (D : ℕ) :
    (↑(at83 (make83 A l g).G ((D*i)%(make83 A l g).G.size)) : ZMod l) =
    (↑(at83 (make83 A l g).G i):ZMod l)^D := by
  letI : Fact l.Prime := ⟨hl⟩
  have hg0 : (g:ZMod l) ≠ 0 := by
    rwa [Ne,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
  have hw : width83 l * (l-1).gcd 6 = l-1 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hw0 : 0 < (make83 A l g).G.size := by
    rw [sizeG83]
    by_contra! h
    rw [show width83 l=0 by omega, zero_mul] at hw
    omega
  have hdiv : l-1 ∣ 6*width83 l := by
    obtain ⟨k,hk⟩ := Nat.gcd_dvd_right (l-1) 6
    refine ⟨k,?_⟩
    calc
      6 * width83 l = width83 l * ((l-1).gcd 6 * k) := by rw [←hk, mul_comm]
      _ = (l-1)*k := by rw [←mul_assoc,hw]
  have hper : ((g:ZMod l)^6)^(width83 l)=1 := by
    obtain ⟨k,hk⟩ := hdiv
    rw [←pow_mul,hk,pow_mul,ZMod.pow_card_sub_one_eq_one hg0,one_pow]
  rw [gCast83 (Nat.mod_lt _ hw0),gCast83 hi,sizeG83,powRem83 hper,
    Nat.mul_comm D i,pow_mul]

theorem sixth83 {z : ℕ} (hz : z < l) : at83 (make83 A l g).sixth z = z^6%l := by
  simp only [make83]
  rw [atFn83 _ hz]

end Stage83

#print axioms Stage83.powTabEq83
#print axioms Stage83.base3_83
#print axioms Stage83.base2_83
#print axioms Stage83.x83
#print axioms Stage83.gCast83
#print axioms Stage83.g83
#print axioms Stage83.sixth83
