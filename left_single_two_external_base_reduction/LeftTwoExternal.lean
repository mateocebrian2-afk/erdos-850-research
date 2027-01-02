import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace LeftTwoExternal

-- 0 character is residue; 1 is nonresidue. 3 has negative
-- character modulo5. Both odd right parts are 1 modulo4.
theorem right_squareclass : ∀ C : Fin 8, ∀ q c d e f : Fin 2,
    C.val%2=1 →
    (3^c.val*C.val^d.val)%4=1 →
    (3^e.val*C.val^f.val)%8=1 →
    (c.val+q.val*d.val)%2=0 →
    (e.val+q.val*f.val)%2=1 →
    c.val=0 ∧ d.val=0 ∧ f.val=1 ∧
    ((C.val=1 ∧ q.val=1 ∧ e.val=0) ∨
     (C.val=3 ∧ q.val=0 ∧ e.val=1)) := by
  intro C q c d e f
  fin_cases C <;> fin_cases q <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;> decide

theorem r_mod120 : ∀ r : Fin 120,
    r.val%8=7 → r.val%3=2 → r.val%5=1 → r.val=71 := by decide

theorem center_factor_residues : ∀ S T : Fin 8, ∀ i j : Fin 2,
    (S.val=1 ∨ S.val=7) → (T.val=1 ∨ T.val=7) →
    S.val^i.val%8=7 → T.val^j.val%8=1 →
    S.val=7 ∧ i.val=1 := by decide

theorem center_v3_impossible : ∀ S : Fin 8, ∀ i : Fin 2,
    (S.val=1 ∨ S.val=7) →
    S.val^i.val%8≠3 ∧ S.val^i.val%8≠5 := by decide

theorem center_j_even : ∀ t : Fin 3, ∀ h j : Fin 2,
    t.val^h.val%3=2 → t.val^j.val%3=1 →
    t.val=2 ∧ h.val=1 ∧ j.val=0 := by decide

theorem exact_u12 : (2^12-1:ℕ)=3^2*5*7*13 := by decide
theorem exact_u24 : (2^24-1:ℕ)=3^2*5*7*13*17*241 := by decide
theorem exact_u36 :
    (2^36-1:ℕ)=3^3*5*7*13*19*37*73*109 := by decide

theorem no_r_u24 : ∀ r : Fin 242,
    (r.val=3 ∨ r.val=5 ∨ r.val=7 ∨ r.val=13 ∨ r.val=17 ∨ r.val=241) →
    r.val%120≠71 := by
  intro r h
  rcases h with h|h|h|h|h|h <;> omega

theorem twoR_minus7 :
    (2*4-1:ℕ)=7 ∧ 2*4^2-1=31 ∧ 31%3=1 := by decide

-- A common center prime is strictly less than r since its other
-- distinct center prime is >=3.
theorem center_prime_lt_r (s t r v : ℤ)
    (hs:0<s) (ht:3≤t) (hv:1≤v) (hr:1<r)
    (h:s*t*v=2*r+1) : s<r := by
  have hst:3≤t*v := by
    have hp := mul_nonneg (show 0≤t by omega) (show 0≤v-1 by omega)
    nlinarith only [hp,ht]
  have hp := mul_nonneg (le_of_lt hs) (show 0≤t*v-3 by omega)
  nlinarith only [hp,h,hr]

-- Large factors exceed the product of the smaller support powers.
theorem eta_at_least_two_bound (r : ℤ) (hr:7≤r) :
    (r+1)*(2*r+1)<32*(2*r^2-1) := by
  have h := mul_nonneg (show 0≤r by omega) (show 0≤r-7 by omega)
  nlinarith only [h,hr]

theorem primitive_quotient_bound (r Z : ℤ) (hr:7≤r) (hZ:2*r≤Z) :
    (r+1)*(2*r+1)<32*(Z^2-Z+1) := by
  have hp := mul_nonneg (show 0≤Z-2*r by omega) (show 0≤Z+2*r-1 by omega)
  have h := eta_at_least_two_bound r hr
  have h2 := mul_nonneg (show 0≤r by omega) (show 0≤r-1 by omega)
  nlinarith only [hp,h,h2]

theorem plus_eta_one (r S K : ℤ) (hr:7≤r) (hS:1≤S) (hK:S+1≤K) :
    (r+1)*S<2*r*K+1 := by
  have hp := mul_nonneg (show 0≤2*r by omega) (show 0≤K-S-1 by omega)
  have hRS := mul_nonneg (show 0≤r-1 by omega) (show 0≤S by omega)
  nlinarith only [hp,hRS,hr]

theorem minus_eta_one (r S K : ℤ) (hr:7≤r) (hS:3≤S) (hK:S-1≤K) :
    (r+1)*S<2*r*K-1 := by
  have hp := mul_nonneg (show 0≤2*r by omega) (show 0≤K-S+1 by omega)
  have hRS := mul_nonneg (show 0≤r-1 by omega) (show 0≤S-3 by omega)
  nlinarith only [hp,hRS,hr]

-- Primitive divisors in the two square-plus-one layers: with only
-- one external prime allowed outside the minus factor, at least
-- three distinct supporting primes of residue 1 modulo4 are needed.
theorem dyadic_budget (a b : ℕ)
    (ha:1≤a) (hb:1≤b) (hneed:2≤a∨2≤b) : 3≤a+b := by omega

-- g=4 and 5 in F, w odd => eta even if 3 in plus.
theorem g4_eta_even : ∀ w eta : Fin 2,
    w.val=1 → (w.val+eta.val)%2=1 → eta.val=0 := by decide

theorem plus_three_one_parities : ∀ a b : Fin 2,
    (3^a.val*1^b.val)%8=1 → (a.val=1∨b.val=1) →
    a.val=0 ∧ b.val=1 := by decide

theorem square_five_one_parities : ∀ a b : Fin 2,
    (5^a.val*1^b.val)%8=1 → (a.val=1∨b.val=1) →
    a.val=0 ∧ b.val=1 := by decide

theorem plus_three_seven_parities : ∀ a b : Fin 2,
    (3^a.val*7^b.val)%8=1 → a.val=0 ∧ b.val=0 := by decide

theorem w_mod4_five_plus : ∀ w : Fin 4,
    w.val%2=0 → 2^w.val%5=4 → w.val=2 := by decide

-- If 3 and the residue-7 center gap exponents are even, the
-- remaining unequal exponents have their smaller-X even valuations.
theorem plus_square_transfer (a b c d : ℕ)
    (ha:a%2=0) (hb:b%2=0) (hc:c%2=0) (hd:d%2=0) :
    (a+b+c+d)%2=0 := by omega

theorem final_u_b_parity : ∀ w eta : Fin 4,
    w.val=2 → eta.val%2=1 →
    (2*w.val)%8=4 ∧ (2*eta.val+1)%4=3 := by decide

#print axioms right_squareclass
#print axioms r_mod120
#print axioms center_factor_residues
#print axioms center_v3_impossible
#print axioms center_j_even
#print axioms exact_u12
#print axioms exact_u24
#print axioms exact_u36
#print axioms no_r_u24
#print axioms twoR_minus7
#print axioms center_prime_lt_r
#print axioms eta_at_least_two_bound
#print axioms primitive_quotient_bound
#print axioms plus_eta_one
#print axioms minus_eta_one
#print axioms dyadic_budget
#print axioms g4_eta_even
#print axioms plus_three_one_parities
#print axioms square_five_one_parities
#print axioms plus_three_seven_parities
#print axioms w_mod4_five_plus
#print axioms plus_square_transfer
#print axioms final_u_b_parity


-- If both centers were residue 7 modulo8, X has odd/even exponents,
-- nonsquare Y has odd/odd. Negative characters at 5 force the second
-- center QR, so its even X power is 1 mod5, contrary to 5∤R.
theorem both7_character : ∀ s t : Fin 2,
    s.val=1 → (s.val+t.val)%2=1 → t.val=0 := by decide

theorem qr_even_power_one5 : ∀ t j : Fin 5,
    (t.val=1 ∨ t.val=4) → j.val%2=0 →
    t.val^j.val%5=1 := by decide

theorem R_coprime5 : ∀ R : Fin 5,
    (2*R.val+1)%5=1 → R.val=0 := by decide

theorem t_even_nr5 : ∀ t j R : Fin 5,
    (t.val=2 ∨ t.val=3) → j.val%2=0 → R.val≠0 →
    t.val^j.val%5=(2*R.val+1)%5 →
    j.val=2 ∧ R.val=4 := by decide

#print axioms both7_character
#print axioms qr_even_power_one5
#print axioms R_coprime5
#print axioms t_even_nr5


theorem w2_C_impossible :
    (2^(2*2)-1:ℕ)=15 ∧ 3*5=15 := by decide

theorem minus_q7 : ∀ q : Fin 8, ∀ e : Fin 2,
    q.val%2=1 → e.val=1 → q.val^e.val%8=7 → q.val=7 := by decide

theorem C3_plus_parities : ∀ a g b k : Fin 2,
    (3^a.val*3^g.val*7^b.val*5^k.val)%8=1 →
    (a.val+g.val+b.val)%2=0 ∧ b.val=k.val := by decide

theorem C1_plus_parities : ∀ a b k : Fin 2,
    (3^a.val*7^b.val*5^k.val)%8=1 →
    a.val=b.val ∧ b.val=k.val := by decide

#print axioms w2_C_impossible
#print axioms minus_q7
#print axioms C3_plus_parities
#print axioms C1_plus_parities

end LeftTwoExternal
