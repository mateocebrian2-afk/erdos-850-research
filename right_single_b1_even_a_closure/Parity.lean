import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace RightBOneParity

theorem power_period {M : Type*} [Monoid M] (x : M) (d n : ℕ)
    (h : x^d=1) : x^n=x^(n%d) := by
  calc
    x^n = x^(n%d+d*(n/d)) := by rw [Nat.mod_add_div]
    _ = x^(n%d) := by rw [pow_add,pow_mul,h,one_pow,mul_one]

theorem three_mod8 (n : ℕ) :
    (3 : ZMod 8)^n=1 ∨ (3 : ZMod 8)^n=3 := by
  rw [power_period (3:ZMod 8) 2 n (by decide)]
  have hn : n%2=0 ∨ n%2=1 := by omega
  rcases hn with h | h <;> rw [h] <;> decide

theorem three_one_even (n : ℕ) (h : (3:ZMod 8)^n=1) :
    n%2=0 := by
  rw [power_period (3:ZMod 8) 2 n (by decide)] at h
  by_contra hn
  have hh : n%2=1 := by omega
  rw [hh] at h
  exact (by decide : (3:ZMod 8)^1≠1) h

theorem three_three_odd (n : ℕ) (h : (3:ZMod 8)^n=3) :
    n%2=1 := by
  rw [power_period (3:ZMod 8) 2 n (by decide)] at h
  by_contra hn
  have hh : n%2=0 := by omega
  rw [hh] at h
  exact (by decide : (3:ZMod 8)^0≠3) h

theorem five_five_odd (n : ℕ) (h : (5:ZMod 8)^n=5) :
    n%2=1 := by
  rw [power_period (5:ZMod 8) 2 n (by decide)] at h
  by_contra hn
  have hh : n%2=0 := by omega
  rw [hh] at h
  exact (by decide : (5:ZMod 8)^0≠5) h

theorem mod7_odd_power_table : ∀ c d : Fin 6,
    c.val%2=1 → d.val%2=1 →
    (5:ZMod 7)^d.val=(3:ZMod 7)^c.val+2 →
    c.val=1 ∧ d.val=1 := by decide

theorem consecutive_odd_powers (c d : ℕ) (hc:c%2=1) (hd:d%2=1)
    (h : (5:ℕ)^d=(3:ℕ)^c+2) :
    c=1 ∧ d=1 := by
  have h7 := congrArg (fun x : ℕ => (x:ZMod 7)) h
  push_cast at h7
  rw [power_period (5:ZMod 7) 6 d (by decide),
      power_period (3:ZMod 7) 6 c (by decide)] at h7
  let C : Fin 6 := ⟨c%6, Nat.mod_lt _ (by decide)⟩
  let D : Fin 6 := ⟨d%6, Nat.mod_lt _ (by decide)⟩
  have hC : C.val%2=1 := by dsimp [C]; omega
  have hD : D.val%2=1 := by dsimp [D]; omega
  have ht := mod7_odd_power_table C D hC hD h7
  have hc1 : c%6=1 := ht.1
  have hd1 : d%6=1 := ht.2
  have heq : c=1 := by
    by_contra hn
    have hc2 : c≥2 := by omega
    obtain ⟨k,hk⟩ : ∃ k : ℕ, c=2+k := ⟨c-2, by omega⟩
    have hz : (3:ZMod 9)^c=0 := by
      rw [hk,pow_add,show (3:ZMod 9)^2=0 by decide,zero_mul]
    have h9 := congrArg (fun x : ℕ => (x:ZMod 9)) h
    push_cast at h9
    rw [hz,power_period (5:ZMod 9) 6 d (by decide),hd1] at h9
    exact (by decide : (5:ZMod 9)^1≠0+2) h9
  subst c
  constructor
  · rfl
  · by_contra hn
    have hd2 : d≥2 := by omega
    obtain ⟨k,hk⟩ : ∃ k : ℕ, d=2+k := ⟨d-2, by omega⟩
    rw [hk,pow_add] at h
    norm_num at h
    have hp : 0 < (5:ℕ)^k := by positivity
    omega

theorem C_dvd_one (R C : ℤ)
    (h1 : C∣R-1) (h2 : C∣2*R-1) : C∣1 := by
  obtain ⟨k,hk⟩ := h1
  obtain ⟨l,hl⟩ := h2
  refine ⟨l-2*k, ?_⟩
  linear_combination hl-2*hk

theorem C_dvd_five (R C : ℤ)
    (h1 : C∣R-1) (h2 : C∣4*R+1) : C∣5 := by
  obtain ⟨k,hk⟩ := h1
  obtain ⟨l,hl⟩ := h2
  refine ⟨l-4*k, ?_⟩
  linear_combination hl-4*hk

theorem high_factor_orientation (R T : ℤ)
    (hr : R%4=1) (ht : T%4=0) (h : R=T+1 ∨ R=T-1) :
    R=T+1 := by omega

theorem high_factor_small (R : ℤ)
    (h : R=2+1 ∨ R=2-1) : R<61 := by omega

theorem two_left_even (v : ℕ)
    (h : (2:ZMod 3)^v=1) : v%2=0 := by
  rw [power_period (2:ZMod 3) 2 v (by decide)] at h
  by_contra hn
  have hh : v%2=1 := by omega
  rw [hh] at h
  exact (by decide : (2:ZMod 3)^1≠1) h

theorem two_center_odd (v : ℕ)
    (h : (2:ZMod 3)^(v+1)=1) : v%2=1 := by
  have hh := two_left_even (v+1) h
  omega

theorem four_center_even (n : ℕ)
    (h : (4:ZMod 3)*(-1:ZMod 3)^n=1) : n%2=0 := by
  rw [power_period (-1:ZMod 3) 2 n (by decide)] at h
  by_contra hn
  have hh : n%2=1 := by omega
  rw [hh] at h
  exact (by decide : (4:ZMod 3)*(-1:ZMod 3)^1≠1) h

theorem four_power5 : ∀ r : ZMod 5, r≠0 → r^4=1 := by decide

theorem center_forces_five (r : ZMod 5) (n : ℕ)
    (hn:n%2=0) (hr:r≠0) : (16:ZMod 5)*r^(2*n)=1 := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, n=2*k := ⟨n/2, by omega⟩
  rw [hk,show 2*(2*k)=4*k by omega,pow_mul,four_power5 r hr,one_pow]
  decide

theorem center_transfer_pos (N z A : ℤ) (hz:N∣z-1) :
    N∣A*z-1 ↔ N∣A-1 := by
  obtain ⟨k,hk⟩ := hz
  constructor
  · intro h
    obtain ⟨l,hl⟩ := h
    refine ⟨l-A*k,?_⟩
    linear_combination hl-A*hk
  · intro h
    obtain ⟨l,hl⟩ := h
    refine ⟨l+A*k,?_⟩
    linear_combination hl+A*hk

theorem center_transfer_neg (N z A : ℤ) (hz:N∣z-1) :
    N∣z-A ↔ N∣A-1 := by
  obtain ⟨k,hk⟩ := hz
  constructor
  · intro h
    obtain ⟨l,hl⟩ := h
    refine ⟨k-l,?_⟩
    linear_combination hk-hl
  · intro h
    obtain ⟨l,hl⟩ := h
    refine ⟨k-l,?_⟩
    linear_combination hk-hl

theorem residues_3_5 : ∀ c d : Fin 2,
    (3:ZMod 8)^c.val*(5:ZMod 8)^d.val=7 →
    c.val=1 ∧ d.val=1 := by decide

theorem residues_3_5_center_square : ∀ c d : Fin 2,
    (3:ZMod 8)^c.val*(5:ZMod 8)^d.val=1 →
    c.val=0 ∧ d.val=0 := by decide

theorem residues_3_7 : ∀ c d : Fin 2,
    (3:ZMod 8)^c.val*(7:ZMod 8)^d.val=7 →
    c.val=0 ∧ d.val=1 := by decide

theorem residues_5_7 : ∀ c d : Fin 2,
    (5:ZMod 8)^c.val*(7:ZMod 8)^d.val=7 →
    c.val=0 ∧ d.val=1 := by decide

theorem residues_3_7_square : ∀ c d : Fin 2,
    (3:ZMod 8)^c.val*(7:ZMod 8)^d.val=1 →
    c.val=0 ∧ d.val=0 := by decide

theorem residues_5_7_square : ∀ c d : Fin 2,
    (5:ZMod 8)^c.val*(7:ZMod 8)^d.val=1 →
    c.val=0 ∧ d.val=0 := by decide

theorem mersenne24 :
    (2^24-1 : ℕ)=3^2*5*7*13*17*241 := by decide

theorem r241_center : (2*241-1 : ℕ)=13*37 ∧
    ¬ (37 ∣ (2^24-1 : ℕ)) := by decide

theorem r241_only : ∀ r : Fin 242,
    (r.val=3 ∨ r.val=5 ∨ r.val=7 ∨ r.val=13 ∨ r.val=17 ∨ r.val=241) →
    r.val≥61 → r.val=241 := by
  intro r h hr
  rcases h with h | h | h | h | h | h <;> omega

theorem layer_odd_3 : ∀ p : Fin 8, ∀ e : Fin 2,
    (p.val=1 ∨ p.val=3 ∨ p.val=5 ∨ p.val=7) →
    (p.val^e.val : ℕ)%8=3 →
    p.val=3 ∧ e.val=1 := by decide

theorem layer_odd_5 : ∀ p : Fin 8, ∀ e : Fin 2,
    (p.val=1 ∨ p.val=3 ∨ p.val=5 ∨ p.val=7) →
    (p.val^e.val : ℕ)%8=5 →
    p.val=5 ∧ e.val=1 := by decide

#print axioms power_period
#print axioms three_mod8
#print axioms three_one_even
#print axioms three_three_odd
#print axioms five_five_odd
#print axioms mod7_odd_power_table
#print axioms consecutive_odd_powers
#print axioms C_dvd_one
#print axioms C_dvd_five
#print axioms high_factor_orientation
#print axioms high_factor_small
#print axioms two_left_even
#print axioms two_center_odd
#print axioms four_center_even
#print axioms four_power5
#print axioms center_forces_five
#print axioms center_transfer_pos
#print axioms center_transfer_neg
#print axioms residues_3_5
#print axioms residues_3_5_center_square
#print axioms residues_3_7
#print axioms residues_5_7
#print axioms residues_3_7_square
#print axioms residues_5_7_square
#print axioms mersenne24
#print axioms r241_center
#print axioms r241_only
#print axioms layer_odd_3
#print axioms layer_odd_5

end RightBOneParity
