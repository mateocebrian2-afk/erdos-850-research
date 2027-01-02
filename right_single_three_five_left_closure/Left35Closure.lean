import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace RightThreeFiveLeftClosure

-- w=2, v=4: the equal common exponent divides 15.
theorem common_left_exponent :
    (2^4-1:ℕ)=15 ∧ 15%9≠0 ∧ 15%25≠0 := by decide

theorem w2_three_surplus : ∀ a eta U : Fin 3,
    a.val=(2*eta.val+1)%3 →
    (6+6*((a.val*U.val)%3))%9=6 →
    (3+6*((eta.val*U.val)%3))%9=0 →
    (U.val=1 ∨ U.val=2) → U.val=1 := by decide

theorem five_surplus_mod16 : ∀ c : Fin 4,
    (5*3^c.val)%16=15 → c.val=1 := by decide

theorem five_surplus_mod5 : ∀ u : Fin 4,
    u.val%2=1 → 2^u.val%5≠1 := by decide

theorem five_surplus_c_order : ∀ c : Fin 4,
    c.val=1 → 3^(c.val-1)%5=1 := by decide

-- Odd n: s^n=1 mod 3 and mod 5 implies s=1 there.
theorem odd_power_mod3 : ∀ s n : Fin 3,
    n.val%2=1 → s.val^n.val%3=1 → s.val=1 := by decide

theorem odd_power_mod5 : ∀ s n : Fin 5,
    (n.val=1 ∨ n.val=3) → s.val^n.val%5=1 → s.val=1 := by decide

-- Exact quotient after cancelling the unchanged center prime power.
theorem center_quotient (K R v L M : ℤ)
    (hK:K≠0) (h:K*(L-M)=K*2*R*v) : L-M=2*R*v := by
  have hh : K*(L-M-2*R*v)=0 := by linear_combination h
  have hz := (mul_eq_zero.mp hh).resolve_left hK
  linarith

theorem center_prime_lt_r (s t r v : ℤ)
    (hs:0<s) (ht:3≤t) (hv:1≤v)
    (h:s*t*v=2*r-1) : s<r := by
  have hst : 3≤t*v := by
    have hp := mul_nonneg (show 0≤t by omega) (show 0≤v-1 by omega)
    nlinarith only [hp,ht]
  have hp := mul_nonneg (le_of_lt hs) (show 0≤t*v-3 by omega)
  nlinarith only [hp,h,hs]

-- A positive divisor larger than one has a prime divisor. Here every prime
-- divisor of the odd order must be 3 or 5. We isolate the elementary
-- implication from the exact order-divisibility hypotheses.
theorem order_small_prime (n d q : ℕ)
    (hd:d∣n) (hqd:q∣d) (hq:q=3 ∨ q=5) :
    3∣n ∨ 5∣n := by
  rcases hq with h|h
  · left
    rw[h] at hqd
    exact dvd_trans hqd hd
  · right
    rw[h] at hqd
    exact dvd_trans hqd hd

theorem w2_order_contradiction (n d q : ℕ)
    (hd:d∣n) (hqd:q∣d) (hq:q=3 ∨ q=5)
    (h3:¬3∣n) (h5:¬5∣n) : False := by
  rcases order_small_prime n d q hd hqd hq with h|h
  · exact h3 h
  · exact h5 h

-- Primitive-order cover: all divisors >1 of n must appear among three
-- possible exact orders. If n contains two distinct primes r,q, then these
-- orders already have to cover r,q,r*q.
theorem three_order_budget (r q n A B C : ℕ)
    (hr:1<r) (hq:1<q) (hne:r≠q) (hrq:r*q∣n) (hn:0<n)
    (hcover:∀ d:ℕ,1<d → d∣n → d=A ∨ d=B ∨ d=C) :
    n=r*q := by
  have hrD : r∣n := dvd_trans ⟨q,rfl⟩ hrq
  have hqD : q∣n := dvd_trans ⟨r,by ring⟩ hrq
  have hrl : r<r*q := by
    have hp := Nat.mul_lt_mul_of_pos_left hq (show 0<r by omega)
    simpa using hp
  have hql : q<r*q := by
    have hp := Nat.mul_lt_mul_of_pos_right hr (show 0<q by omega)
    simpa using hp
  have hnge : r*q≤n := Nat.le_of_dvd hn hrq
  have hR := hcover r hr hrD
  have hQ := hcover q hq hqD
  have hRQ := hcover (r*q) (by omega) hrq
  have hN := hcover n (by omega) (dvd_refl n)
  rcases hR with hR|hR|hR <;>
    rcases hQ with hQ|hQ|hQ <;>
    rcases hRQ with hRQ|hRQ|hRQ <;>
    rcases hN with hN|hN|hN <;> omega

-- Final order assignment: order rq cannot occur at r, at p (its
-- group order has no factor q), or at the smaller center t.
theorem terminal_order_impossible (r q n t A B C : ℕ)
    (hr:1<r) (hq:1<q) (hn:n=r*q) (ht:t<r)
    (hA:A<r) (hB:¬q∣B) (hC:C<t)
    (hcover:n=A ∨ n=B ∨ n=C) : False := by
  have hrl : r<r*q := by
    have hp := Nat.mul_lt_mul_of_pos_left hq (show 0<r by omega)
    simpa using hp
  rcases hcover with h|h|h
  · omega
  · apply hB
    refine ⟨r,?_⟩
    rw[←h,hn,Nat.mul_comm]
  · omega

#print axioms common_left_exponent
#print axioms w2_three_surplus
#print axioms five_surplus_mod16
#print axioms five_surplus_mod5
#print axioms five_surplus_c_order
#print axioms odd_power_mod3
#print axioms odd_power_mod5
#print axioms center_quotient
#print axioms center_prime_lt_r
#print axioms order_small_prime
#print axioms w2_order_contradiction
#print axioms three_order_budget
#print axioms terminal_order_impossible

end RightThreeFiveLeftClosure
