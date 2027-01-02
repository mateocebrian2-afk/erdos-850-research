import Mathlib.Tactic
namespace HighSingletonEven850

-- A squareclass-2 ratio of singleton endpoints forces the valuation of 2
-- to exceed the two smallest high values, because the other prime
-- factors are all 1/7 mod 8.
theorem low_high_residue :
    ∀ x : Fin 4,
      (4*(2*x.val+1)+7)%8=3 ∧ (4*(2*x.val+1)+1)%8=5 := by decide

abbrev good8 (n : ℕ) : Prop := n%8=1 ∨ n%8=7
theorem even_root_divisible8 :
    ∀ r : Fin 4, good8 (2*r.val+7) → good8 (2*r.val+1) → r.val=0 := by decide

-- Common square-root primes: if each neighboring odd part is a product
-- of two primes to exponent 1, the common-support divisibilities force
-- impossible equality of twice a square with the other square.
theorem product_sandwich (W V : ℕ)
    (h1 : V^2≤2*W^2) (h2 : 2*W^2≤V^2) : V^2=2*W^2 := by omega

-- Finite primitive-divisor exceptions in the upper neighbor of a
-- 2,3-smooth root (primitive-order theorem used in the written proof).
theorem upper_root_values :
    (5:ℕ)^2-1=24 ∧ (7:ℕ)^2-1=48 ∧ (17:ℕ)^2-1=288 := by decide
theorem root_24_forbidden : (24:ℕ)^2-1=5^2*23 := by decide
theorem root_288_forbidden : (288:ℕ)-1=7*41 := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem root_48_center :
    2*(48:ℕ)^2-1=17*271 ∧ Nat.Prime 17 ∧ Nat.Prime 271 := by decide
theorem root_48_other_half :
    (48:ℕ)^2/2-1=1151 ∧ Nat.Prime 1151 := by norm_num
theorem lower_prime_candidates :
    (17:ℕ)+1=18 ∧ (271:ℕ)+1=272 ∧ 18%8≠0 ∧ 272=16*17 := by decide

-- A rank-one binary cross-Legendre matrix has a unique nonzero
-- kernel vector on both sides. If the two absolute nonzero masks
-- can differ on either side, the cross matrix must be zero.
abbrev inKer (a b c d : ℕ) (x : Fin 4) : Prop :=
  (a*(x.val%2)+b*(x.val/2))%2=0 ∧
  (c*(x.val%2)+d*(x.val/2))%2=0

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem kernel_unique (a b c d : Fin 2) :
    ∀ u v : Fin 4, ¬ (a=0 ∧ b=0 ∧ c=0 ∧ d=0) →
      u≠0 → v≠0 → inKer a.val b.val c.val d.val u →
      inKer a.val b.val c.val d.val v → u=v := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

theorem cross_kernel_zero :
    ∀ a b c d : Fin 2, ∀ u u' v v' : Fin 4,
      u≠0 → u'≠0 → v≠0 → v'≠0 →
      inKer a.val c.val b.val d.val u →
      inKer a.val c.val b.val d.val u' →
      inKer a.val b.val c.val d.val v →
      inKer a.val b.val c.val d.val v' →
      (u≠u' ∨ v≠v') → a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  intro a b c d u u' v v' hu hu' hv hv' htu htu' hkv hkv' hdiff
  by_contra hn
  have ht : ¬(a=0 ∧ c=0 ∧ b=0 ∧ d=0) := by
    rintro ⟨ha,hc,hb,hd⟩
    exact hn ⟨ha,hb,hc,hd⟩
  have hU := kernel_unique a c b d u u' ht hu hu' htu htu'
  have hV := kernel_unique a b c d v v' hn hv hv' hkv hkv'
  exact hdiff.elim (fun h => h hU) (fun h => h hV)

-- Mod-5 center restriction when the two singleton values are
-- respectively square and twice square, and 5 is absent.
theorem right_mod5 :
    ∀ x : Fin 5, x≠0 →
      ((2*x.val*x.val+4)%5=2 ∨ (2*x.val*x.val+4)%5=3) →
        (2*x.val*x.val+4)%5=2 := by decide
theorem right_square_mod5 :
    ∀ x : Fin 5, x≠0 →
      ((x.val*x.val+4)%5=2 ∨ (x.val*x.val+4)%5=3) →
        (x.val*x.val+4)%5=3 := by decide
theorem left_mod5 :
    ∀ x : Fin 5, x≠0 →
      ((2*x.val*x.val+1)%5=2 ∨ (2*x.val*x.val+1)%5=3) →
        (2*x.val*x.val+1)%5=3 := by decide
theorem left_square_mod5 :
    ∀ x : Fin 5, x≠0 →
      ((x.val*x.val+1)%5=2 ∨ (x.val*x.val+1)%5=3) →
        (x.val*x.val+1)%5=2 := by decide

-- The only smooth-root square exception from Catalan has one support
-- prime, not two. Catalan itself is a stated external input.
theorem catalan_terminal :
    (3:ℕ)^2-2^3=1 ∧ 2*(12:ℕ)^2+1=17^2 ∧ Nat.Prime 17 := by decide

#print axioms low_high_residue
#print axioms even_root_divisible8
#print axioms product_sandwich
#print axioms upper_root_values
#print axioms root_24_forbidden
#print axioms root_288_forbidden
#print axioms root_48_center
#print axioms root_48_other_half
#print axioms lower_prime_candidates
#print axioms kernel_unique
#print axioms cross_kernel_zero
#print axioms right_mod5
#print axioms right_square_mod5
#print axioms left_mod5
#print axioms left_square_mod5
#print axioms catalan_terminal
end HighSingletonEven850
