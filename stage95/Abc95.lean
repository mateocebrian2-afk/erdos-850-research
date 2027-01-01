import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
For a triple starting at y, its center is Y = y+1.
The only external input to the final implications is an explicit hypothesis,
the rational abc inequality with a chosen exponent and constant. No external
result is imported here. The radical and transfer lemmas are elementary.
-/
namespace Stage95
set_option maxHeartbeats 1500000

def primeProd95 (n : ℕ) := ∏ p ∈ n.primeFactors, p

def upperRad95 (y : ℕ) := primeProd95 (y*(y+1)*(y+2))

def denomProd95 (x y : ℕ) :=
  x / Nat.gcd x y * ((x+1) / Nat.gcd (x+1) (y+1)) *
    ((x+2) / Nat.gcd (x+2) (y+2))

private theorem radTransfer {m n : ℕ} (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p∣m → p∣n) : primeProd95 m ∣ n := by
  refine dvd_trans (Finset.prod_dvd_prod_of_subset m.primeFactors n.primeFactors id ?_)
    (Nat.prod_primeFactors_dvd n)
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  exact Nat.mem_primeFactors.mpr ⟨hp',h p hp' (Nat.dvd_of_mem_primeFactors hp),hn.ne'⟩

private theorem slot {p y : ℕ} (hp : p.Prime) (hd : p ∣ y*(y+1)*(y+2)) :
    ∃ i : ℕ, i≤2 ∧ p ∣ y+i := by
  rcases hp.dvd_mul.mp hd with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · exact ⟨0,by decide,h⟩
    exact ⟨1,by decide,h⟩
  exact ⟨2,by decide,h⟩

/-- Only inclusion of the upper prime supports into the lower ones is required. -/
theorem radicalGap95 {x y : ℕ} (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p∣y+i → p∣x+i) :
    upperRad95 y ∣ y-x ∧ upperRad95 y < y+1 := by
  have hd : upperRad95 y ∣ y-x := by
    apply radTransfer (by omega)
    intro p hp d
    obtain ⟨i,hi,hu⟩ := slot hp d
    have H := Nat.dvd_sub hu (hs i hi p hp hu)
    rw [show y+i-(x+i)=y-x by omega] at H
    exact H
  exact ⟨hd, (Nat.le_of_dvd (by omega : 0<y-x) hd).trans_lt (by omega)⟩

/-- A radical lower bound can upper-bound the product of the three denominators. -/
theorem radicalDenom95 {x y : ℕ} (hx : 0<x)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p∣y+i → p∣x+i) :
    denomProd95 x y * upperRad95 y ∣ x*(x+1)*(x+2) := by
  let G := Nat.gcd x y * Nat.gcd (x+1) (y+1) * Nat.gcd (x+2) (y+2)
  have hg (i : ℕ) : 0 < Nat.gcd (x+i) (y+i) := Nat.gcd_pos_of_pos_left _ (by omega)
  have g : 0 < G := Nat.mul_pos (Nat.mul_pos (hg 0) (hg 1)) (hg 2)
  have h : upperRad95 y ∣ G := by
    apply radTransfer g
    intro p hp d
    obtain ⟨i,hi,hu⟩ := slot hp d
    have hh := Nat.dvd_gcd (hs i hi p hp hu) hu
    rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hh _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh _) _
    exact dvd_mul_of_dvd_right hh _
  have he : denomProd95 x y * G = x*(x+1)*(x+2) := by
    let d (i : ℕ) := (x+i) / Nat.gcd (x+i) (y+i)
    have hl (i : ℕ) : d i * Nat.gcd (x+i) (y+i) = x+i :=
      Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    change d 0 * d 1 * d 2 * G = _
    calc
      _ = (d 0 * Nat.gcd (x+0) (y+0)) * (d 1 * Nat.gcd (x+1) (y+1)) *
            (d 2 * Nat.gcd (x+2) (y+2)) := by unfold G; simp only [add_zero]; ring
      _ = _ := by rw [hl,hl,hl,add_zero]
  rw [←he]
  exact mul_dvd_mul (dvd_refl _) h

/-- Uniform transfer at an arbitrary scale, including the case a = b. -/
theorem budget95 {x y a b C : ℕ} (hx : 0 < x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p∣y+i → p∣x+i)
    (h : (y+1)^a ≤ C * (upperRad95 y)^b) :
    (y+1)^a * (denomProd95 x y)^b ≤ C * (x*(x+1)*(x+2))^b ∧
      (y+1)^a ≤ C * (y-x)^b := by
  have hd := Nat.le_of_dvd (by positivity : 0<x*(x+1)*(x+2)) (radicalDenom95 hx hs)
  have hg := Nat.le_of_dvd (by omega : 0<y-x) (radicalGap95 hxy hs).1
  refine ⟨?_,h.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hg _))⟩
  calc
    _ ≤ C * (upperRad95 y)^b * (denomProd95 x y)^b := Nat.mul_le_mul_right _ h
    _ = C * (denomProd95 x y * upperRad95 y)^b := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hd _)

/-- Rational abc at parameter n with a natural-number constant K. This is a
    proposition, not a declaration that the inequality holds. -/
def rationalInput95 (n K : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a+b=c →
    (c:ℝ) ≤ (K:ℝ) * (primeProd95 (a*b*c) : ℝ) ^ (1 + 1 / ((n:ℝ)+1))

private theorem abcFactors95 (y : ℕ) :
    primeProd95 (1 * (y*(y+2)) * (y+1)^2) = upperRad95 y := by
  rw [one_mul]
  unfold upperRad95 primeProd95
  congr 1
  ext p
  simp only [Nat.mem_primeFactors]
  by_cases hp : p.Prime
  · have h2 : p ∣ (y+1)^2 ↔ p ∣ y+1 := ⟨hp.dvd_of_dvd_pow,
      fun h => h.trans (dvd_pow_self _ (by decide : 2 ≠ 0))⟩
    simp only [hp.dvd_mul,h2]
    simp [or_assoc,or_comm,or_left_comm]
  simp [hp]

/-- Apply the input at 1 + y(y+2) = (y+1)², clearing the rational exponent. -/
theorem abcPower95 {n K y : ℕ} (hy : 0<y) (habc : rationalInput95 n K) :
    (y+1)^(2*(n+1)) ≤ K^(n+1)*(upperRad95 y)^(n+2) := by
  have hh := habc 1 (y*(y+2)) ((y+1)^2) (by decide) (by positivity)
    (Nat.coprime_one_left _) (by ring)
  rw [abcFactors95] at hh
  have h := pow_le_pow_left₀ (by positivity) hh (n+1)
  have he : (1 + 1 / ((n:ℝ)+1)) * ((n+1:ℕ):ℝ) = ((n+2:ℕ):ℝ) := by
    push_cast
    rw [add_mul,div_mul_cancel₀ _ (by positivity)]
    ring
  rw [mul_pow,←Real.rpow_mul_natCast (by positivity : 0 ≤ (upperRad95 y:ℝ)), he,
      Real.rpow_natCast] at h
  rw [pow_mul]
  exact_mod_cast h

/-- This conclusion is conditional only on the stated rational inequality.
    It has no restriction on height ratios or on multiplicities. -/
theorem abcTransfer95 {n K x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p∣y+i → p∣x+i)
    (habc : rationalInput95 n K) :
    (y+1)^(2*(n+1)) * (denomProd95 x y)^(n+2) ≤ K^(n+1)*(x*(x+1)*(x+2))^(n+2) ∧
    (y+1)^(2*(n+1)) ≤ K^(n+1)*(y-x)^(n+2) ∧ (y+1)^n < K^(n+1) := by
  have h := abcPower95 (hx.trans hxy) habc
  obtain ⟨hd,hg⟩ := budget95 hx hxy hs h
  refine ⟨hd,hg,?_⟩
  have hK : 0 < K^(n+1) := Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hg)
  have hu := hg.trans_lt (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left (by omega : y-x<y+1) (by omega : n+2≠0)) hK)
  rw [show 2*(n+1)=n+(n+2) by omega,pow_add] at hu
  exact Nat.lt_of_mul_lt_mul_right hu

/-- A useful specialization to exponent 3/2. -/
theorem abcHalf95 {K x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → p∣y+i → p∣x+i)
    (habc : rationalInput95 1 K) :
    (y+1)^4 * (denomProd95 x y)^3 ≤ K^2*(x*(x+1)*(x+2))^3 ∧
    (y+1)^4 ≤ K^2*(y-x)^3 ∧ y+1 < K^2 := by
  obtain ⟨hd,hg,hu⟩ := abcTransfer95 hx hxy hs habc
  exact ⟨hd,hg,by rw [pow_one] at hu; exact hu⟩

end Stage95
#print axioms Stage95.radicalGap95
#print axioms Stage95.radicalDenom95
#print axioms Stage95.budget95
#print axioms Stage95.abcPower95
#print axioms Stage95.abcTransfer95
#print axioms Stage95.abcHalf95
