import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace RightOddGCD

theorem pow_period {M : Type*} [Monoid M] (x : M) (d n : ℕ)
    (h : x^d=1) : x^n=x^(n%d) := by
  calc
    x^n = x^(n%d+d*(n/d)) := by rw [Nat.mod_add_div]
    _ = x^(n%d) := by rw [pow_add,pow_mul,h,one_pow,mul_one]

theorem fixed_mul_power {M : Type*} [Monoid M] (c r : M)
    (h : c*r=c) (n : ℕ) : c*r^n=c := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,←mul_assoc,ih,h]

theorem power_five_mod8 (n : ℕ) :
    (5:ZMod 8)^n=1 ∨ (5:ZMod 8)^n=5 := by
  rw [pow_period (5:ZMod 8) 2 n (by decide)]
  have hn : n%2=0 ∨ n%2=1 := by omega
  rcases hn with h | h <;> rw [h] <;> decide

theorem power_three_mod8 (n : ℕ) :
    (3:ZMod 8)^n=1 ∨ (3:ZMod 8)^n=3 := by
  rw [pow_period (3:ZMod 8) 2 n (by decide)]
  have hn : n%2=0 ∨ n%2=1 := by omega
  rcases hn with h | h <;> rw [h] <;> decide

theorem five_left_ne_three_seven (n : ℕ) :
    (5:ZMod 8)^n≠3 ∧ (5:ZMod 8)^n≠7 := by
  rcases power_five_mod8 n with h|h <;> rw[h] <;> decide

theorem three_left_ne_seven (n : ℕ) : (3:ZMod 8)^n≠7 := by
  rcases power_three_mod8 n with h|h <;> rw[h] <;> decide

theorem power_three_order16 (n : ℕ)
    (h : (3:ZMod 16)^n=3) : n%4=1 := by
  rw [pow_period (3:ZMod 16) 4 n (by decide)] at h
  have hn : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  rcases hn with hn|hn|hn|hn
  · rw[hn] at h
    exact ((by decide : (3:ZMod 16)^0≠3) h).elim
  · exact hn
  · rw[hn] at h
    exact ((by decide : (3:ZMod 16)^2≠3) h).elim
  · rw[hn] at h
    exact ((by decide : (3:ZMod 16)^3≠3) h).elim

theorem alpha_one_mod4 (r : ZMod 16) (n alpha : ℕ)
    (hR : 4*r=4)
    (h : (3:ZMod 16)^alpha=4*r^n-1) : alpha%4=1 := by
  rw [fixed_mul_power 4 r hR n] at h
  exact power_three_order16 alpha h

theorem odd_3mod5_power (n : ℕ) (hn:n%2=1) :
    (3:ZMod 5)^n=3 ∨ (3:ZMod 5)^n=2 := by
  rw [pow_period (3:ZMod 5) 4 n (by decide)]
  have h : n%4=1 ∨ n%4=3 := by omega
  rcases h with h|h <;> rw[h] <;> decide

theorem split_center_left_obstruction (n alpha : ℕ)
    (hn:n%2=1) (ha:alpha%4=1) :
    (3:ZMod 5)^alpha≠4*3^n-1 := by
  rw[pow_period (3:ZMod 5) 4 alpha (by decide),ha]
  rcases odd_3mod5_power n hn with h|h <;> rw[h] <;> decide

-- Valuations of the two terms being added may cancel only when equal.
-- Inputs: e = valuation of 2^E-1 (or 2^v-1);
-- y = valuation of the smaller corresponding entry, k = valuation of a.
-- If k>0, the relevant exponent is coprime to a, hence e=1.
theorem transfer_growth_coprime (x y e k : ℕ) (hy:0<y)
    (hc:k=0 ∨ e=1)
    (hlt:e<y+k → x=e) (hg:y<x) : k=0 := by
  by_contra hk
  have he := hc.resolve_left hk
  have hx := hlt (by omega)
  omega

theorem transfer_minimum (x y e k : ℕ) (hy:0<y)
    (hc:k=0 ∨ e=1)
    (hlt:e<y+k → x=e) (hgt:y+k<e → x=y+k)
    (heq:e=y+k → e≤x) (hne:x≠y) :
    e=min x y := by
  by_cases hk:k=0
  · have hu : y+k=y := by omega
    rw[hu] at hlt hgt heq
    by_cases h:e<y
    · have hx := hlt h
      omega
    · by_cases hh:y<e
      · have hx := hgt hh
        omega
      · have hx := heq (by omega)
        omega
  · have he := hc.resolve_left hk
    have hx := hlt (by omega)
    omega

theorem unequal_gap_multiplier (x y e mE : ℕ)
    (h1:e=min x y) (h2:mE+1=min x y) :
    mE=e-1 := by omega

theorem centre_growth_odd (x y mE : ℕ)
    (hy:y%2=0) (hg:y<x) (h:mE+1=min x y) :
    mE%2=1 := by omega

theorem centre_decrease_even (x y mE : ℕ)
    (hx:x%2=1) (hd:x<y) (h:mE+1=min x y) :
    mE%2=0 := by omega

theorem centre_parity_criterion (x y mE : ℕ)
    (hx:x%2=1) (hy:y%2=0) (h:mE+1=min x y) :
    (y<x ↔ mE%2=1) := by omega

theorem centre_square_multiplier_no_growth (x1 x2 y1 y2 m1 m2 : ℕ)
    (h1:x1%2=1) (h2:x2%2=1) (h3:y1%2=0) (h4:y2%2=0)
    (hm1:m1+1=min x1 y1) (hm2:m2+1=min x2 y2)
    (he1:m1%2=0) (he2:m2%2=0):
    x1<y1 ∧ x2<y2 := by omega

theorem both_grow_bound (A B E Y : ℤ)
    (hA:0<A) (hB:0<B) (hY:Y=15*A*B) (hE:A*B∣E) (hEp:0<E) :
    Y≤15*E := by
  obtain ⟨k,hk⟩ := hE
  have hAB : 0<A*B := by positivity
  have hkpos : 0<k := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hAB) h
    linarith
  have hh := mul_le_mul_of_nonneg_left (show 1≤k by omega) (le_of_lt hAB)
  nlinarith only [hh,hY,hk]

theorem four_gap_layers (Z : ℤ) :
    Z^4-1=(Z-1)*(Z+1)*(Z^2+1) := by ring

theorem eight_gap_layers (Z : ℤ) :
    Z^8-1=(Z-1)*(Z+1)*(Z^2+1)*(Z^4+1) := by ring

theorem sum_square_size (Z r : ℤ) (hr:1≤r) (hZ:2*r≤Z) :
    2*r-1<Z^2+1 := by
  have hZp : 0≤Z := by linarith
  have hsub : 0≤Z-2*r := by linarith
  have hh := mul_nonneg hZp hsub
  nlinarith

theorem pure_dyadic_exception (v a g : ℕ)
    (hv:v=g) (ha:a=2*g+1) : a-v-1=g := by omega

theorem budget_extra (z tau : ℕ) (h:tau+1≤4+z) : tau≤3+z := by omega

theorem budget_dyadic (z j tau : ℕ)
    (hj:1≤j) (h:2*(j+1)≤tau) (h2:tau≤4+z) :
    j-1≤z := by omega

theorem four_different_divisors (g : ℕ) (hg:6≤g) :
    1<2 ∧ 2<g/2 ∧ g/2<g := by omega

theorem small_even_g (g : ℕ) (hg:2≤g) (hg':g≤4) (he:g%2=0) :
    g=2 ∨ g=4 := by omega

theorem dyadic_budget_two (g j z : ℕ)
    (h2:g=2^j) (h:2≤g) (hz:j-1≤z) (hz0:z=0) : g=2 := by
  have hj : j≤1 := by omega
  interval_cases j <;> simp_all

theorem adjacent_mod8_cases : ∀ a b : Fin 8,
    (a.val=1 ∨ a.val=3 ∨ a.val=5) →
    (b.val=1 ∨ b.val=3 ∨ b.val=5) →
    (a.val+2)%8=b.val →
    (a.val=1 ∧ b.val=3) ∨ (a.val=3 ∧ b.val=5) := by decide

theorem gap_no_order4 (g : ℕ) (hg:g%4=2) : ¬4∣g := by omega

#print axioms pow_period
#print axioms fixed_mul_power
#print axioms power_five_mod8
#print axioms power_three_mod8
#print axioms five_left_ne_three_seven
#print axioms three_left_ne_seven
#print axioms power_three_order16
#print axioms alpha_one_mod4
#print axioms odd_3mod5_power
#print axioms split_center_left_obstruction
#print axioms transfer_growth_coprime
#print axioms transfer_minimum
#print axioms unequal_gap_multiplier
#print axioms centre_growth_odd
#print axioms centre_decrease_even
#print axioms centre_parity_criterion
#print axioms centre_square_multiplier_no_growth
#print axioms both_grow_bound
#print axioms four_gap_layers
#print axioms eight_gap_layers
#print axioms sum_square_size
#print axioms pure_dyadic_exception
#print axioms budget_extra
#print axioms budget_dyadic
#print axioms four_different_divisors
#print axioms small_even_g
#print axioms dyadic_budget_two
#print axioms adjacent_mod8_cases
#print axioms gap_no_order4

end RightOddGCD
