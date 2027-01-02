import Mathlib.Tactic
namespace EndpointCatalogue850

-- A finite modular power calculation, independent of any analytic theorem.
theorem pow_period {R : Type*} [Monoid R] (x : R) (n k : ℕ)
    (h : x^k = 1) : x^n = x^(n%k) := by
  calc
    x^n = x^(n%k+k*(n/k)) := by rw [Nat.mod_add_div]
    _ = x^(n%k) := by rw [pow_add,pow_mul,h,one_pow,mul_one]

theorem no_square_two : ∀ x : ZMod 5, x^2 ≠ 2 := by decide
theorem no_square_three : ∀ x : ZMod 5, x^2 ≠ 3 := by decide

theorem left_odd (x : ZMod 5) (n : ℕ) (h : x^n=2) : n%2=1 := by
  by_contra hn
  have he : n/2*2=n := by omega
  have hs : (x^(n/2))^2=2 := by rw [←pow_mul,he,h]
  exact no_square_two _ hs

theorem right_odd (x : ZMod 5) (n : ℕ) (h : x^n=3) : n%2=1 := by
  by_contra hn
  have he : n/2*2=n := by omega
  have hs : (x^(n/2))^2=3 := by rw [←pow_mul,he,h]
  exact no_square_three _ hs

theorem three_mod5_two (n : ℕ) (h : (3:ZMod 5)^n=2) : n%4=3 := by
  rw [pow_period (3:ZMod 5) n 4 (by decide)] at h
  have H : ∀ i : Fin 4, (3:ZMod 5)^i.val=2 → i.val=3 := by decide
  exact H ⟨n%4,Nat.mod_lt _ (by decide)⟩ h

theorem three_mod5_one (n : ℕ) (h : (3:ZMod 5)^n=1) : n%4=0 := by
  rw [pow_period (3:ZMod 5) n 4 (by decide)] at h
  have H : ∀ i : Fin 4, (3:ZMod 5)^i.val=1 → i.val=0 := by decide
  exact H ⟨n%4,Nat.mod_lt _ (by decide)⟩ h

theorem three_mod16 (n : ℕ) (h : n%4=3) : (3:ZMod 16)^n=11 := by
  rw [pow_period (3:ZMod 16) n 4 (by decide),h]
  decide

theorem quotient_four_mod16 (y : ℕ) (h : (4*y)%16=12) : y%4=3 := by omega

theorem odd_dvd_two_pow {b : ℕ} (hodd : b%2=1) (t : ℕ) (h : b ∣ 2^t) :
    b=1 := by
  induction t with
  | zero =>
      simpa using h
  | succ t ih =>
      obtain ⟨k,hk⟩ := h
      rw [pow_succ] at hk
      have hm := congrArg (fun z : ℕ => z%2) hk
      rw [Nat.mul_mod (2^t) 2 2, Nat.mul_mod b k 2, hodd] at hm
      simp at hm
      have hk2 : k=2*(k/2) := by omega
      have h' : b ∣ 2^t := by
        refine ⟨k/2,?_⟩
        rw [hk2] at hk
        nlinarith
      exact ih h'

-- The primitive-order conclusion (external Zsigmondy) ensures each
-- orientation has at most one exponent. This is purely arithmetic.
theorem plus_orientation_unique (b c o : ℕ) (h : o=2*b) (h' : o=2*c) :
    b=c := by omega
theorem minus_orientation_unique (g j o : ℕ) (h : o=g) (h' : o=j) :
    g=j := by omega

theorem opposite_nontrivial (b g t : ℕ) (hb : b%2=1)
    (h : g>1 → b ∣ 2^t) : b=1 ∨ g≤1 := by
  by_cases hg : g>1
  · exact Or.inl (odd_dvd_two_pow hb t (h hg))
  · exact Or.inr (by omega)

-- Terminal modular deductions for the A=3 exceptional branch.
theorem Bmod4_from_odd_power :
    ∀ x : ZMod 4, ∀ n : Fin 2, x^(n.val+2) = 3 → x=3 := by decide

theorem mersenne_mod5 (t : ℕ) (ht : t%2=1) :
    (2:ZMod 5)^t-1=1 ∨ (2:ZMod 5)^t-1=2 := by
  rw [pow_period (2:ZMod 5) t 4 (by decide)]
  have hh : t%4=1 ∨ t%4=3 := by omega
  rcases hh with hh|hh <;> rw [hh] <;> decide

theorem neg_repunit_fourth (h : ℕ) (hh : (3:ZMod 5)^h=1) : 4∣h := by
  have h0 := three_mod5_one h hh
  exact ⟨h/4,by omega⟩

theorem mod9_terminal (B : ℕ) (b h : ℕ)
    (hb : b≥2) (hB : (B:ZMod 9)=1)
    (heq : (3:ZMod 9)^b+1=4*(B:ZMod 9)^h) : False := by
  have hbb : b=2+(b-2) := by omega
  have hz : (3:ZMod 9)^b=0 := by
    conv_lhs => rw [hbb,pow_add]
    rw [show (3:ZMod 9)^2=0 by decide,zero_mul]
  rw [hz,hB,one_pow,zero_add,mul_one] at heq
  exact (by decide : (1:ZMod 9) ≠ 4) heq

-- The only positive-base square-repunit exceptional branch from
-- Ljunggren has endpoint centers 23 and 485, not both divisible by 5.
theorem positive_exception : (23:ℕ)%5≠0 ∧ (485:ℕ)%5=0 := by decide

-- Full case-split wrapper: the three implication assumptions are exactly
-- the arithmetic branches proved in the accompanying manuscript from
-- primitive divisors, Ljunggren, and the final finite congruences.
theorem opposite_closed (b g : ℕ) (hb : b>0) (hg : g>0)
    (hside : b=1 ∨ g≤1)
    (bothOne : b=1 → g=1 → False)
    (onlyLeftOne : b=1 → g>1 → False)
    (onlyRightOne : b>1 → g=1 → False) : False := by
  rcases hside with h|h
  · by_cases hg1 : g=1
    · exact bothOne h hg1
    · exact onlyLeftOne h (by omega)
  · have hg1 : g=1 := by omega
    by_cases hb1 : b=1
    · exact bothOne hb1 hg1
    · exact onlyRightOne (by omega) hg1

#print axioms pow_period
#print axioms left_odd
#print axioms right_odd
#print axioms three_mod5_two
#print axioms three_mod5_one
#print axioms three_mod16
#print axioms quotient_four_mod16
#print axioms odd_dvd_two_pow
#print axioms plus_orientation_unique
#print axioms minus_orientation_unique
#print axioms opposite_nontrivial
#print axioms Bmod4_from_odd_power
#print axioms mersenne_mod5
#print axioms neg_repunit_fourth
#print axioms mod9_terminal
#print axioms positive_exception
#print axioms opposite_closed
end EndpointCatalogue850
