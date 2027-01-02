import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace RightOddB

-- Right endpoint residues, and the geometric quotient derived from
-- (r-1)F = r^b-1, all modulo 5.
theorem odd_b_mod5 : ∀ r b F : Fin 5,
    (r.val=2 ∨ r.val=3 ∨ r.val=4) →
    (b.val=1 ∨ b.val=3) →
    (r.val^b.val%5=2 ∨ r.val^b.val%5=4) →
    ((r.val+4)*F.val)%5=(r.val^b.val+4)%5 →
    (r.val=2 → b.val=1 ∧ F.val=1) ∧
    (r.val=3 → b.val=3 ∧ F.val=3) ∧
    (r.val=4 → F.val=1) := by decide

theorem cube_quotient_mod5 : ∀ r F : Fin 5,
    (r.val^3%5=2 ∨ r.val^3%5=4) →
    (3*F.val)%5=(r.val^2+r.val+1)%5 →
    (r.val=3 ∧ F.val=1) ∨ (r.val=4 ∧ F.val=2) := by decide

theorem odd_root_mod5 : ∀ C k : Fin 5,
    (k.val=1 ∨ k.val=3) →
    (C.val^k.val%5=1 → C.val=1) ∧
    ((C.val^k.val%5=2 ∨ C.val^k.val%5=3) →
      (C.val=2 ∨ C.val=3)) := by decide

-- r=2 mod5, or b=3 with r=3 mod5:
-- C = 1 mod4 and 1 mod5 cannot give the two required residues.
theorem C_one_impossible : ∀ C : Fin 20, ∀ c d : Fin 4,
    C.val%4=1 → C.val%5=1 →
    (3^c.val*C.val^d.val)%4=3 →
    (3^c.val*C.val^d.val)%5=1 → False := by decide

-- r=3 mod5 for b>3.
theorem C_three_impossible : ∀ C : Fin 20, ∀ c d : Fin 4,
    C.val%4=3 → (C.val%5=2 ∨ C.val%5=3) →
    (3^c.val*C.val^d.val)%4=3 →
    (3^c.val*C.val^d.val)%5=1 → False := by decide

theorem three_power_residue : ∀ c : Fin 4,
    3^c.val%5=3 → c.val%2=1 := by decide

theorem reversed_difference : ∀ L H : Fin 5,
    L.val=3 → H.val=1 → (L.val+2)%5≠H.val := by decide

theorem r_four_v : ∀ a v : Fin 4,
    v.val%2=0 → (2^v.val*4^a.val)%5=4 →
    (a.val%2=1 → v.val=0) ∧ (v.val=2 → a.val%2=0) := by decide

theorem common_squareclass : ∀ C : Fin 8, ∀ c d e : Fin 2,
    C.val%2=1 → c.val=1 →
    (3^c.val*C.val^d.val)%8=7 →
    (3^e.val*C.val)%4=3 →
    C.val=5 ∧ d.val=1 ∧ e.val=1 := by decide

theorem even_u : ∀ u e : Fin 4,
    e.val%2=1 → (2^u.val*3^e.val)%5=3 → u.val%2=0 := by decide

theorem b3_c4_d_parity : ∀ C : Fin 20, ∀ c d : Fin 4,
    C.val%4=1 → (C.val%5=2 ∨ C.val%5=3) →
    (3^c.val*C.val^d.val)%4=3 →
    (3^c.val*C.val^d.val)%5=3 →
    c.val%2=1 ∧ d.val%2=0 := by decide

theorem b3_product_mod8 : ∀ C : Fin 8, ∀ c d : Fin 2,
    C.val%2=1 → c.val=1 → d.val=0 →
    (3^c.val*C.val^d.val)%8=3 := by decide

theorem odd_square_mod8 : ∀ C : Fin 8, C.val%2=1 → C.val^2%8=1 := by decide

-- Exact trace identity U_(2k+1)-1=2 U_k T_(k+1)
-- from T_k^2-3U_k^2=1 and multiplication by 2+sqrt(3).
theorem pell_trace (T U : ℤ) (h:T^2-3*U^2=1) :
    T^2+3*U^2+4*T*U-1=2*U*(2*T+3*U) := by
  linear_combination h

theorem pell_transform_norm (T U : ℤ) :
    (2*T-3*U)^2-3*(2*U-T)^2=T^2-3*U^2 := by ring

-- The final modular power contradiction is independent of primality
-- or the particular modulus; all that is needed is -1 ≠ 1.
theorem odd_power_conflict {R : Type*} [CommRing R] (z : R) (c d : ℕ)
    (hc:c%2=1) (h1:z^c=1) (h2:z^d= -1) (hne:(-1:R)≠1) : False := by
  have he : c=2*(c/2)+1 := by omega
  have hp : (-1:R)^c= -1 := by
    conv_lhs => rw[he,pow_succ,pow_mul]
    norm_num
  have h : (z^c)^d=(z^d)^c := by
    calc
      (z^c)^d = z^(c*d) := by rw[pow_mul]
      _ = z^(d*c) := by rw[Nat.mul_comm c d]
      _ = (z^d)^c := by rw[pow_mul]
  rw[h1,h2,one_pow,hp] at h
  exact hne h.symm

#print axioms odd_b_mod5
#print axioms cube_quotient_mod5
#print axioms odd_root_mod5
#print axioms C_one_impossible
#print axioms C_three_impossible
#print axioms three_power_residue
#print axioms reversed_difference
#print axioms r_four_v
#print axioms common_squareclass
#print axioms even_u
#print axioms b3_c4_d_parity
#print axioms b3_product_mod8
#print axioms odd_square_mod8
#print axioms pell_trace
#print axioms pell_transform_norm
#print axioms odd_power_conflict


-- b=2: 5 external fixes r^2=4 modulo 5.
theorem b2_r_mod5 : ∀ r : Fin 5,
    ((2*r.val^2)%5=3 ∨ (2*r.val^2)%5=4) →
    r.val=2 ∨ r.val=3 := by decide

theorem b2_a_even : ∀ r : Fin 5, ∀ a v : Fin 4,
    (r.val=2 ∨ r.val=3) → v.val%2=0 →
    (2^v.val*r.val^a.val)%5=4 → a.val%2=0 := by decide

theorem b2_quotient_mod5 : ∀ r F : Fin 5,
    (r.val=2 ∨ r.val=3) → (2*F.val)%5=(r.val+1)%5 →
    (r.val=2 ∧ F.val=4) ∨ (r.val=3 ∧ F.val=2) := by decide

theorem b2_r2_c_odd : ∀ c d : Fin 4,
    (3^c.val*4^d.val)%5=3 → c.val%2=1 := by decide

theorem b2_r2_u_even : ∀ u e : Fin 4,
    e.val%2=1 → (2^(u.val+3)*3^e.val)%5=1 →
    u.val%2=0 := by decide

theorem b2_r3_c_one_impossible : ∀ C : Fin 40, ∀ c d : Fin 4,
    C.val%4=1 → (C.val%5=2 ∨ C.val%5=3) →
    (3^c.val*C.val^d.val)%4=3 →
    (3^c.val*C.val^d.val)%5=3 →
    (3^c.val*C.val^d.val)%8=7 → False := by decide

theorem b2_r3_u3_impossible : ∀ e : Fin 4,
    e.val%2=0 → (4*3^e.val)%5=2 → False := by decide

theorem seven_and_three_parities : ∀ c d : Fin 2,
    (3^c.val*7^d.val)%8=7 → c.val=0 ∧ d.val=1 := by decide

theorem power97 : (2^24:ℕ)%97=96 := by decide
theorem inverse97 : (2*7^2:ℕ)%97=1 := by decide

theorem b2_left_e_parities : ∀ e : Fin 4,
    (3^e.val%5=2 → e.val=3) ∧ (3^e.val%5=4 → e.val=2) := by decide

theorem b2_left_r3_C_power : ∀ F : Fin 5,
    (4*F.val)%5=2 → F.val=3 := by decide

theorem b2_left_r3_d_even : ∀ C : Fin 20, ∀ c d : Fin 4,
    C.val%4=1 → (C.val%5=2 ∨ C.val%5=3) →
    (3^c.val*C.val^d.val)%4=3 →
    (3^c.val*C.val^d.val)%5=3 →
    c.val%2=1 ∧ d.val%2=0 := by decide

#print axioms b2_r_mod5
#print axioms b2_a_even
#print axioms b2_quotient_mod5
#print axioms b2_r2_c_odd
#print axioms b2_r2_u_even
#print axioms b2_r3_c_one_impossible
#print axioms b2_r3_u3_impossible
#print axioms seven_and_three_parities
#print axioms power97
#print axioms inverse97
#print axioms b2_left_e_parities
#print axioms b2_left_r3_C_power
#print axioms b2_left_r3_d_even


-- r=3 mod4: b even and external 5 forces b=2 mod4.
theorem r_three_even_b : ∀ r : Fin 5, ∀ b : Fin 4,
    r.val≠0 → b.val%2=0 →
    (r.val^b.val%5=2 ∨ r.val^b.val%5=4) →
    (r.val=2 ∨ r.val=3) ∧ b.val=2 := by decide

theorem r_three_e_mod5 : ∀ r : Fin 5, ∀ e : Fin 4,
    (r.val=2 ∨ r.val=3) →
    (2*3^e.val+1)%5=r.val →
    (r.val=2 ∧ e.val=1) ∨ (r.val=3 ∧ e.val=0) := by decide

theorem r_three_left_C_mod5 : ∀ r : Fin 5, ∀ F : Fin 5,
    (r.val=2 ∨ r.val=3) → (2*F.val+1)%5=r.val →
    (r.val=2 ∧ F.val=3) ∨ (r.val=3 ∧ F.val=1) := by decide

theorem signed_geometric_residue : ∀ F : Fin 5,
    (4*F.val)%5=4 → F.val=1 := by decide

theorem r_three_r2_u_e : ∀ u e : Fin 4,
    (2^(u.val+3)*3^e.val)%5=3 → (u.val+e.val)%2=0 := by decide

theorem r_three_r3_u_e : ∀ u e : Fin 4,
    (2^(u.val+3)*3^e.val)%5=4 → (u.val+e.val)%2=1 := by decide

theorem r_three_same_C : ∀ C : Fin 8, ∀ c d e : Fin 2,
    C.val%2=1 →
    (c.val+d.val)%2=1 →
    (3^c.val*C.val^d.val)%8=7 →
    (3^e.val*C.val)%4=3 →
    C.val=7 ∧ c.val=0 ∧ d.val=1 ∧ e.val=0 := by decide

theorem mersenne_mod5 : ∀ h : Fin 4,
    h.val%2=1 → ((2^h.val+4)%5=2 ∨ (2^h.val+4)%5=3) →
    h.val=3 := by decide

theorem mersenne_127 :
    (2^7-1:ℕ)=127 ∧ (127^2-1:ℕ)=2^8*3^2*7 := by decide

#print axioms r_three_even_b
#print axioms r_three_e_mod5
#print axioms r_three_left_C_mod5
#print axioms signed_geometric_residue
#print axioms r_three_r2_u_e
#print axioms r_three_r3_u_e
#print axioms r_three_same_C
#print axioms mersenne_mod5
#print axioms mersenne_127


-- Left singleton: r^a = 1 or 3 modulo5, and (r+1)F = r^a+1.
theorem left_odd_a_mod5 : ∀ r F a : Fin 5,
    (r.val=1 ∨ r.val=2 ∨ r.val=3) → (a.val=1 ∨ a.val=3) →
    (r.val^a.val%5=1 ∨ r.val^a.val%5=3) →
    ((r.val+1)*F.val)%5=(r.val^a.val+1)%5 →
    (r.val=1 → F.val=1) ∧
    (r.val=2 → a.val=3 ∧ F.val=3) ∧
    (r.val=3 → a.val=1 ∧ F.val=1) := by decide

theorem left_r2_impossible : ∀ C : Fin 20, ∀ c d v : Fin 4,
    C.val%4=3 → (C.val%5=2 ∨ C.val%5=3) →
    v.val%2=1 →
    (3^c.val*C.val^d.val)%4=1 →
    (2^v.val*3^c.val*C.val^d.val)%5=4 → False := by decide

theorem left_r3_impossible : ∀ C : Fin 20, ∀ c d v : Fin 4,
    C.val%4=1 → C.val%5=1 → v.val%2=1 →
    (3^c.val*C.val^d.val)%4=1 →
    (2^v.val*3^c.val*C.val^d.val)%5=4 → False := by decide

theorem left_r1_c_even : ∀ c v : Fin 4,
    v.val%2=1 → (2^v.val*3^c.val)%5=2 → c.val%2=0 := by decide

theorem left_r1_C_one : ∀ C : Fin 4, ∀ c d : Fin 2,
    C.val%2=1 → c.val=0 → d.val=1 →
    (3^c.val*C.val^d.val)%4=1 → C.val=1 := by decide

theorem left_r1_Y_impossible : ∀ C : Fin 20, ∀ e f : Fin 4,
    C.val%4=1 → C.val%5=1 →
    (3^e.val*C.val^f.val)%4=1 →
    (3^e.val*C.val^f.val)%5=2 → False := by decide

-- Signed cyclotomic factor at a=3.
theorem left_cube_quotient : ∀ r F : Fin 5,
    (r.val^3%5=1 ∨ r.val^3%5=3) →
    (3*F.val)%5=(r.val^2+5-r.val+1)%5 →
    (r.val=1 ∧ F.val=2) ∨ (r.val=2 ∧ F.val=1) := by decide

theorem left_cube_r1_impossible : ∀ c v : Fin 4,
    c.val%2=0 → v.val%2=1 →
    (2^v.val*3^c.val*2)%5=2 → False := by decide

theorem left_cube_r2_impossible : ∀ c v : Fin 4,
    c.val%2=0 → v.val%2=1 →
    (2^v.val*3^c.val)%5=4 → False := by decide

theorem pell_trace_plus (T U : ℤ) (h:T^2-3*U^2=1) :
    T^2+3*U^2+4*T*U+1=2*T*(T+2*U) := by
  linear_combination -h

theorem left_pell_exception : (3*2*4-1:ℕ)=23 ∧ 23%5=3 := by decide

#print axioms left_odd_a_mod5
#print axioms left_r2_impossible
#print axioms left_r3_impossible
#print axioms left_r1_c_even
#print axioms left_r1_C_one
#print axioms left_r1_Y_impossible
#print axioms left_cube_quotient
#print axioms left_cube_r1_impossible
#print axioms left_cube_r2_impossible
#print axioms pell_trace_plus
#print axioms left_pell_exception


-- Modulo 4 and the quadratic character modulo 5 depend only on parity.
theorem left_r_three_forces_square : ∀ C : Fin 20, ∀ c d e f : Fin 2,
    C.val%2=1 → C.val%5≠0 →
    (3^c.val*C.val^d.val)%4=1 →
    (3^e.val*C.val^f.val)%4=1 →
    ((3^c.val*C.val^d.val)%5=2 ∨ (3^c.val*C.val^d.val)%5=3) →
    ((3^e.val*C.val^f.val)%5=1 ∨ (3^e.val*C.val^f.val)%5=4) →
    e.val=0 ∧ f.val=0 := by decide

#print axioms left_r_three_forces_square

end RightOddB
