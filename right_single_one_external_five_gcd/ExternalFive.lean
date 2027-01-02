import Mathlib.Tactic
import Mathlib.Data.Int.Basic

open scoped BigOperators

namespace ExternalFiveGCD

def geom {R : Type*} [Semiring R] (z : R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range n, z^i

theorem geom_trunc {R : Type*} [Semiring R] (z : R) (hz : z^3=0)
    (n : ℕ) (hn:3≤n) : geom z n=1+z+z^2 := by
  obtain ⟨k,hk⟩ : ∃ k:ℕ, n=3+k := ⟨n-3,by omega⟩
  subst n
  clear hn
  induction k with
  | zero => simp [geom,Finset.sum_range_succ]
  | succ k ih =>
    have hp : z^(3+k)=0 := by rw[pow_add,hz,zero_mul]
    rw [show 3+(k+1)=3+k+1 by omega, geom, Finset.sum_range_succ]
    change geom z (3+k)+z^(3+k)=1+z+z^2
    rw[ih,hp,add_zero]

theorem geom_zero8 (n : ℕ) (hn:3≤n) :
    geom (0:ZMod 8) n=1 := by rw[geom_trunc _ (by decide) _ hn] <;> decide

theorem geom_two8 (n : ℕ) (hn:3≤n) :
    geom (2:ZMod 8) n=7 := by rw[geom_trunc _ (by decide) _ hn] <;> decide

theorem geom_neg_two8 (n : ℕ) (hn:3≤n) :
    geom (-2:ZMod 8) n=3 := by rw[geom_trunc _ (by decide) _ hn] <;> decide

theorem geom_four8 (n : ℕ) (hn:3≤n) :
    geom (4:ZMod 8) n=5 := by rw[geom_trunc _ (by decide) _ hn] <;> decide

theorem geom_neg_four8 (n : ℕ) (hn:3≤n) :
    geom (-4:ZMod 8) n=5 := by rw[geom_trunc _ (by decide) _ hn] <;> decide

theorem shared_quotient_table : ∀ l p : Fin 8, ∀ e : Fin 2,
    l.val%2=1 → p.val%2=1 → l.val≠1 →
    (l.val*p.val^e.val)%8=1 →
    e.val=1 ∧ p=l := by decide

theorem produce_seven_table : ∀ c : Fin 8, ∀ i j : Fin 2,
    (3^i.val*c.val^j.val : ℕ)%8=7 →
    c.val=5 ∨ c.val=7 := by decide

theorem only_one_three_not_seven : ∀ i j : Fin 2,
    (3^i.val*3^j.val:ℕ)%8≠7 := by decide

theorem only_one_five_not_seven : ∀ i j : Fin 2,
    (5^i.val*5^j.val:ℕ)%8≠7 := by decide

theorem one_or_three_no_seven : ∀ i j : Fin 2,
    (3^i.val*1^j.val:ℕ)%8≠7 := by decide

theorem one_or_five_no_seven : ∀ i j : Fin 2,
    (5^i.val*1^j.val:ℕ)%8≠7 := by decide

theorem three_five_square : ∀ i j : Fin 2,
    (3^i.val*5^j.val:ℕ)%8=1 →
    i.val=0 ∧ j.val=0 := by decide

theorem three_seven_square : ∀ i j : Fin 2,
    (3^i.val*7^j.val:ℕ)%8=1 →
    i.val=0 ∧ j.val=0 := by decide

theorem five_seven_square : ∀ i j : Fin 2,
    (5^i.val*7^j.val:ℕ)%8=1 →
    i.val=0 ∧ j.val=0 := by decide

theorem r_eta_parity : ∀ r : ZMod 5, ∀ w n : Fin 4,
    (r=2 ∨ r=4) → (w.val%2=1 ∨ n.val%2=1) →
    ((2:ZMod 5)^w.val*r^n.val=1 ∨ (2:ZMod 5)^w.val*r^n.val= -1) →
    n.val%2=1 ∧ (w.val%2=1 ↔ r=2) := by decide

theorem r_left_four : ∀ r : ZMod 5, ∀ n : Fin 4,
    (r=2 ∨ r=4) → n.val%2=1 →
    ((4:ZMod 5)*r^n.val=1 ∨ (4:ZMod 5)*r^n.val= -1) →
    r=4 ∧ (4:ZMod 5)*r^n.val=1 := by decide

theorem pure_plus_at_v4 (p : ℤ)
    (h:p∣5) (hp:5<p) : False := by
  obtain ⟨k,hk⟩ := h
  have hp0 : 0<p := by omega
  have hkpos : 1≤k := by
    by_contra! hh
    have hnon := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hp0) (show k≤0 by omega)
    linarith
  have hm := mul_le_mul_of_nonneg_left hkpos (le_of_lt hp0)
  linarith

theorem quotient_3_5_mersenne : (3^5+1:ℕ)/4=61 := by decide

theorem quotient_5_5_fermat : (5^5-1:ℕ)/4=11*71 := by decide

theorem residue7_left3_even : ∀ c d : Fin 2,
    (3^c.val*7^d.val:ℕ)%8=7 →
    c.val=0 ∧ d.val=1 := by decide

theorem residue7_center1 : ∀ s t : Fin 2,
    (7^s.val*1^t.val:ℕ)%8=7 → s.val=1 := by decide

theorem residue1_center1 : ∀ s t : Fin 2,
    (7^s.val*1^t.val:ℕ)%8=1 → s.val=0 := by decide

theorem plus_residue_even : ∀ c k : Fin 2,
    (3^c.val*5^k.val:ℕ)%8=1 → c.val=0 ∧ k.val=0 := by decide

theorem minus_residue_parity : ∀ a b k : Fin 2,
    (7^a.val*7^b.val*5^k.val:ℕ)%8=7 →
    k.val=0 ∧ (a.val+b.val)%2=1 := by decide

theorem residue1_five : ∀ k : Fin 2,
    (5^k.val:ℕ)%8=1 → k.val=0 := by decide

theorem QR_times_nonresidue : ∀ c s : ZMod 5, ∀ a b : Fin 4,
    (c=1 ∨ c=4) →
    c^a.val*s^b.val=3 → b.val%2=1 := by decide

theorem ordinal_y_center : ∀ t : ZMod 3, ∀ j : Fin 2,
    t=2 → j.val=1 → t^j.val≠1 := by decide

theorem nonzero_square3 : ∀ t : ZMod 3, t≠0 → t^2=1 := by decide

theorem center_mod3_conflict (t : ZMod 3) (a b : ℕ)
    (ha:a%2=1) (hb:b%2=1)
    (h1:t^a=2) (h2:t^b=1) : False := by
  have hnon : t≠0 := by
    intro hz
    have hpa : a≠0 := by omega
    rw[hz,zero_pow hpa] at h1
    exact (by decide : (0:ZMod 3)≠2) h1
  have hp : t^2=1 := nonzero_square3 t hnon
  obtain ⟨i,hi⟩ : ∃ i:ℕ,a=2*i+1 := ⟨a/2,by omega⟩
  obtain ⟨j,hj⟩ : ∃ j:ℕ,b=2*j+1 := ⟨b/2,by omega⟩
  rw[hi,pow_succ,pow_mul,hp,one_pow,one_mul] at h1
  rw[hj,pow_succ,pow_mul,hp,one_pow,one_mul] at h2
  rw[h1] at h2
  exact (by decide : (2:ZMod 3)≠1) h2

theorem large_eta (r Z : ℤ) (hr:61≤r) (hZ:8*r^3≤Z) :
    (r-1)*(2*r-1)<Z-1 := by
  have hrp : 0<r := by omega
  have h1 := mul_nonneg (show 0≤r by omega) (show 0≤r-1 by omega)
  have h2 := mul_nonneg (sq_nonneg r) (show 0≤r-1 by omega)
  nlinarith only [h1,h2,hr,hZ,sq_nonneg r]

theorem decreasing_three_forces_odd_w (a w : ℕ)
    (he:a%2=0) (h:a=1+w) : w%2=1 := by omega

theorem left_base_three_mod8 (n : ℕ) :
    (3:ZMod 8)^n=1 ∨ (3:ZMod 8)^n=3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw[pow_succ]
    rcases ih with h|h <;> rw[h] <;> decide

theorem v_over_three (w : ℕ) (h:2*w/3=2) (h3:3∣w) : w=3 := by omega

theorem last_resultant_four : ((6+1-3:ℕ)=4) := by decide

#print axioms geom_trunc
#print axioms geom_zero8
#print axioms geom_two8
#print axioms geom_neg_two8
#print axioms geom_four8
#print axioms geom_neg_four8
#print axioms shared_quotient_table
#print axioms produce_seven_table
#print axioms only_one_three_not_seven
#print axioms only_one_five_not_seven
#print axioms one_or_three_no_seven
#print axioms one_or_five_no_seven
#print axioms three_five_square
#print axioms three_seven_square
#print axioms five_seven_square
#print axioms r_eta_parity
#print axioms r_left_four
#print axioms pure_plus_at_v4
#print axioms quotient_3_5_mersenne
#print axioms quotient_5_5_fermat
#print axioms residue7_left3_even
#print axioms residue7_center1
#print axioms residue1_center1
#print axioms plus_residue_even
#print axioms minus_residue_parity
#print axioms residue1_five
#print axioms QR_times_nonresidue
#print axioms ordinal_y_center
#print axioms nonzero_square3
#print axioms center_mod3_conflict
#print axioms large_eta
#print axioms decreasing_three_forces_odd_w
#print axioms left_base_three_mod8
#print axioms v_over_three
#print axioms last_resultant_four

end ExternalFiveGCD
