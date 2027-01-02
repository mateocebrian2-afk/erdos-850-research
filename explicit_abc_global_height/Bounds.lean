import Mathlib.Tactic
import Mathlib.RingTheory.Radical.NatInt

namespace ExplicitAbc850
open UniqueFactorizationMonoid

-- The squared natural-number version of abc at epsilon=1/2.
-- The external theorem provides K = tower 3 102; the downstream implication
-- is independent of the provenance of that bound.
def AbcHalf (K : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a+b=c →
    c^2 ≤ K^2 * (radical (a*b*c))^3

def SameSupport (x y : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ i : ℕ, i < 3 → (p ∣ x+i ↔ p ∣ y+i)

theorem support_divides_gap {x y : ℕ} (hxy : x<y)
    (hs : SameSupport x y) :
    radical (y*(y+2)*(y+1)^2) ∣ y-x := by
  apply (Nat.radical_dvd_iff (by omega : y-x ≠ 0)).2
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have hstep : ∀ i : ℕ, i < 3 → p ∣ y+i → p ∣ y-x := by
    intro i hi hy
    have hx := (hs p hprime i hi).2 hy
    have ht := Nat.dvd_sub hy hx
    have he : y+i-(x+i)=y-x := by omega
    rwa [he] at ht
  apply Nat.mem_primeFactors.mpr
  refine ⟨hprime, ?_, by omega⟩
  rcases hprime.dvd_mul.mp hd with h | h
  · rcases hprime.dvd_mul.mp h with h | h
    · exact hstep 0 (by decide) (by simpa using h)
    · exact hstep 2 (by decide) h
  · exact hstep 1 (by decide) (hprime.dvd_of_dvd_pow h)

theorem radical_gap_lt_center {x y : ℕ} (hxy : x<y)
    (hs : SameSupport x y) :
    radical (y*(y+2)*(y+1)^2) < y+1 := by
  have hd := support_divides_gap hxy hs
  have hle := Nat.le_of_dvd (by omega : 0<y-x) hd
  omega

theorem global_height_bound {K x y : ℕ} (hk : 0<K)
    (ha : AbcHalf K) (hxy : x<y)
    (hs : SameSupport x y) : y+1<K^2 := by
  have hy : 0<y := by omega
  have hp : 0<y*(y+2) := by positivity
  have he : 1+y*(y+2)=(y+1)^2 := by ring
  have h := ha 1 (y*(y+2)) ((y+1)^2) (by decide) hp (by simp) he
  simp only [one_mul] at h
  have hrad := radical_gap_lt_center hxy hs
  have hpow : (radical (y*(y+2)*(y+1)^2))^3 < (y+1)^3 := by
    gcongr
  by_contra! hK
  have hbad : ((y+1)^2)^2 < ((y+1)^2)^2 := calc
    _ ≤ K^2 * (radical (y*(y+2)*(y+1)^2))^3 := h
    _ < K^2 * (y+1)^3 := mul_lt_mul_of_pos_left hpow (by positivity)
    _ ≤ (y+1)*(y+1)^3 := Nat.mul_le_mul_right _ hK
    _ = _ := by ring
  exact (lt_irrefl _ hbad)

-- Endpoint bounds from the two abc inequalities at epsilon=1/4.
-- Klog denotes log K + (5/4) log 6.
theorem endpoint_a1_bound {H R L Klog : ℝ}
    (hR : 0<R) (hC : 2*L<R)
    (habc : H≤Klog+(5/4:ℝ)*(L+R))
    (hsecond : R<Klog+(5/4:ℝ)*L+(H-R)/4) :
    R<8*Klog ∧ H<16*Klog := by
  constructor <;> linarith

theorem endpoint_a_ge_two_bound {H R L Klog : ℝ}
    (hC : 2*L<R)
    (habc : H≤Klog+(5/4:ℝ)*(L+R))
    (ha : 2*R≤H) :
    R<8*Klog ∧ H<16*Klog := by
  constructor <;> linarith

-- Division by the exact gcd gives the primitive triple for a=1.
theorem primitive_ratio {r T G b w : ℝ} (hG : 0<G)
    (hr : 1<r) (hT : 1<T)
    (hb : G*b=T*r-1) (hw : G*w=T-1) :
    r*w<b := by
  have hpos : 0 < G*(b-r*w) := by
    calc
      G*(b-r*w) = G*b-r*(G*w) := by ring
      _ = T*r-1-r*(T-1) := by rw [hb,hw]
      _ = r-1 := by ring
      _ > 0 := by linarith
  exact sub_pos.mp (pos_of_mul_pos_right hpos hG.le)

#print axioms support_divides_gap
#print axioms radical_gap_lt_center
#print axioms global_height_bound
#print axioms endpoint_a1_bound
#print axioms endpoint_a_ge_two_bound
#print axioms primitive_ratio
end ExplicitAbc850
