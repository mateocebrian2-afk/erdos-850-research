import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace RightMixedGlobal

-- 3-left,5-center: characters force u even,e odd,f even,
-- unless the two left squareclasses already agree.
theorem three_left_shapes : ∀ C : Fin 8, ∀ c d : Fin 2,
    C.val%2=1 → (3^c.val*C.val^d.val)%8=7 →
    (C.val=5 ∧ c.val=1 ∧ d.val=1) ∨
    (C.val=7 ∧ c.val=0 ∧ d.val=1) := by decide

theorem three_left_C5 : ∀ u e f : Fin 2,
    e.val=1 → (u.val+e.val)%2=1 → u.val=0 := by decide

theorem three_left_C7 : ∀ u e f : Fin 2,
    (e.val+f.val)%2=1 → (u.val+e.val+f.val)%2=1 →
    u.val=0 := by decide

theorem trace5_shape : ∀ s : Fin 8, ∀ H J : Fin 2,
    (s.val=3 ∨ s.val=7) →
    (5^H.val*s.val^J.val)%8=5 →
    H.val=1 ∧ J.val=0 := by decide

-- 5-left,3-center: the C=3 case cannot have u odd.
theorem C3_minus5_low : ∀ f : Fin 4,
    f.val%2=0 → (2*5^f.val+2)%16=4 := by decide

theorem C3_plusC_low : ∀ C : Fin 8, ∀ e : Fin 2,
    C.val=3 → e.val=1 → (2*C.val^e.val+14)%16=4 := by decide

theorem C7_plus5_low : ∀ f : Fin 4,
    f.val%2=1 →
    (2*5^f.val+14)%16=8 ∧ (2*5^f.val+7)%8=1 := by decide

theorem pure2_neighbor_small :
    (2:ℕ)+1=3 ∧ 4+1=5 ∧ 4-1=3 := by decide

theorem W7_s5 : ∀ H J : Fin 2,
    (3^H.val*5^J.val)%8=7 →
    H.val=1 ∧ J.val=1 := by decide

theorem W7_s7 : ∀ H J : Fin 2,
    (3^H.val*7^J.val)%8=7 →
    H.val=0 ∧ J.val=1 := by decide

-- Odd-coordinate recurrence reduced modulo3. For T=1 or2,
-- no term vanishes. This supplies the new M=s case of the lemma.
def ratioMod3 (T:ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => (4*T-3)%3
  | k+2 => ((4*T-2)*ratioMod3 T (k+1)-ratioMod3 T k)%3

theorem ratioMod3_one (k:ℕ) :
    ratioMod3 1 k=1 ∧ ratioMod3 1 (k+1)=1 := by
  induction k with
  | zero => norm_num [ratioMod3]
  | succ k ih =>
    rcases ih with ⟨h0,h1⟩
    have h : ratioMod3 1 (k+2)=((4*(1:ℤ)-2)*ratioMod3 1 (k+1)-ratioMod3 1 k)%3 := rfl
    constructor
    · exact h1
    · rw[h,h0,h1]
      norm_num

theorem ratioMod3_two (k:ℕ) :
    (ratioMod3 2 k=1 ∨ ratioMod3 2 k=2) ∧
    (ratioMod3 2 (k+1)=1 ∨ ratioMod3 2 (k+1)=2) := by
  induction k with
  | zero => norm_num [ratioMod3]
  | succ k ih =>
    rcases ih with ⟨h0,h1⟩
    have h : ratioMod3 2 (k+2)=((4*(2:ℤ)-2)*ratioMod3 2 (k+1)-ratioMod3 2 k)%3 := rfl
    constructor
    · exact h1
    · rcases h0 with h0|h0 <;> rcases h1 with h1|h1 <;> rw[h,h0,h1] <;> norm_num

theorem ratioMod3_nonzero (T:ℤ) (k:ℕ) (h:T=1 ∨ T=2) :
    ratioMod3 T k≠0 := by
  rcases h with h|h
  · rw[h,(ratioMod3_one k).1]
    decide
  · rw[h]
    rcases (ratioMod3_two k).1 with h|h <;> rw[h] <;> decide

-- Low-degree exceptional factor when M=3s and x0=s^b.
theorem h_mod4_from_s5 : ∀ h : Fin 4,
    3^h.val%16=3 → h.val=1 := by decide

theorem factor3_pell_transfer (B P C y:ℤ)
    (h1:4*B-1=P) (h2:3*B-2*C*y^2=1) :
    3*P-1=8*C*y^2 := by linear_combination 3*h1-4*h2

-- Smooth-factor obstruction: any nontrivial divisor of a smooth
-- positive integer must itself have one of the specified primes.
def SmoothPair (s N:ℕ) : Prop :=
  ∀ p:ℕ, Nat.Prime p → p∣N → p=3 ∨ p=s

theorem nontrivial_divisor (s N D:ℕ) (hs:SmoothPair s N)
    (hd:D∣N) (hD:1<D) : 3∣D ∨ s∣D := by
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show D≠1 by omega)
  rcases hs p hp (dvd_trans hpd hd) with h|h
  · left
    rwa[←h]
  · right
    rwa[←h]

-- Composition and low-index/constant-term obstructions are explicit
-- hypotheses of this kernel-checked reduction.
theorem smooth_index_one (s n F A B:ℕ)
    (hn:0<n) (hs:SmoothPair s F) (hA:1<A) (hB:1<B)
    (hA3:¬3∣A) (hAs:¬s∣A) (hB3:¬3∣B) (hBs:¬s∣B)
    (hdiv3:3∣n→A∣F) (hdivs:s∣n→B∣F)
    (hmod3:¬3∣n→¬3∣F) (hmods:¬s∣n→¬s∣F)
    (hgrowth:1<n→1<F) : n=1 := by
  have hn3 : ¬3∣n := by
    intro h
    rcases nontrivial_divisor s F A hs (hdiv3 h) hA with hh|hh
    · exact hA3 hh
    · exact hAs hh
  have hns : ¬s∣n := by
    intro h
    rcases nontrivial_divisor s F B hs (hdivs h) hB with hh|hh
    · exact hB3 hh
    · exact hBs hh
  by_contra hn1
  have hF := hgrowth (by omega)
  rcases nontrivial_divisor s F F hs (dvd_refl F) hF with h|h
  · exact hmod3 hn3 h
  · exact hmods hns h

theorem two_solutions_transfer (M C A V S U W N:ℤ)
    (hW:W=M*A^2) (hW1:W-1=2*C*V^2)
    (hN:N=M*S^2) (hN1:N-1=2*C*U^2) (hgt:W<N) :
    M*A^2-2*C*V^2=1 ∧ M*S^2-2*C*U^2=1 ∧ A≠S := by
  refine ⟨by linarith, by linarith, ?_⟩
  intro h
  rw[h] at hW
  linarith

#print axioms three_left_shapes
#print axioms three_left_C5
#print axioms three_left_C7
#print axioms trace5_shape
#print axioms C3_minus5_low
#print axioms C3_plusC_low
#print axioms C7_plus5_low
#print axioms pure2_neighbor_small
#print axioms W7_s5
#print axioms W7_s7
#print axioms ratioMod3_one
#print axioms ratioMod3_two
#print axioms ratioMod3_nonzero
#print axioms h_mod4_from_s5
#print axioms factor3_pell_transfer
#print axioms nontrivial_divisor
#print axioms smooth_index_one
#print axioms two_solutions_transfer

end RightMixedGlobal
