import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace RightBothCenterGlobal

-- W−1 is −1 modulo 3 and modulo 5.
theorem e_odd_of_minus : ∀ P : Fin 15, ∀ e l : Fin 4,
    P.val%3≠0 → P.val%5≠0 →
    (2^l.val*P.val^e.val)%3=2 →
    (2^l.val*P.val^e.val)%5=4 →
    e.val%2=1 := by decide

theorem f_even_mu_even : ∀ Q : Fin 5, ∀ f mu : Fin 4,
    f.val%2=0 →
    (2^mu.val*Q.val^f.val)%5=1 →
    mu.val%2=0 := by decide

-- Abstract character arithmetic: 0 positive, 1 negative.
theorem c_odd_from_characters : ∀ p3 p5 q3 q5 c d : Fin 2,
    (p3.val+p5.val)%2=1 → q3.val=q5.val →
    (p3.val*c.val+q3.val*d.val)%2=0 →
    (p5.val*c.val+q5.val*d.val)%2=1 →
    c.val=1 := by decide

theorem trace_W_square : ∀ H J : Fin 2,
    (3^H.val*5^J.val)%8=1 →
    H.val=0 ∧ J.val=0 := by decide

theorem trace_W15_square : ∀ H J : Fin 2,
    (3^H.val*5^J.val)%8=7 →
    H.val=1 ∧ J.val=1 := by decide

theorem square_trace_exception :
    ((225^2+1)/2:ℕ)=17*1489 ∧ 113-1=16*7 := by decide

-- W=3 mod8, lambda=1, mu=2:
-- W=3 mod16 gives P^e,Q^f both 1 mod4, impossible.
theorem W3_mod16 : ∀ P Q e f : Fin 4,
    (2*P.val^e.val)%4=2 →
    (P.val^e.val)%4=1 →
    (Q.val^f.val)%4=1 →
    (P.val^e.val*Q.val^f.val)%4≠3 := by decide

-- W=11 mod16 gives P=5 mod8; Y odd-part residue 3
-- forces Q=3 or7 mod8, f odd. X residue7 forces Q=3,d odd.
theorem W11_X_parity : ∀ Q : Fin 8, ∀ c d f : Fin 2,
    Q.val%2=1 → c.val=1 →
    (5*Q.val^f.val)%4=3 →
    (5^c.val*Q.val^d.val)%8=7 →
    Q.val=3 ∧ d.val=1 ∧ f.val=1 := by decide

theorem W5_chars : ∀ c d : Fin 2,
    c.val=1 → (c.val+d.val)%2=0 → d.val=1 := by decide

theorem W7_wrong_residue : ∀ Q : Fin 8, ∀ c d : Fin 2,
    Q.val%2=1 → c.val=1 → d.val=0 →
    (3^c.val*Q.val^d.val)%8≠7 := by decide

theorem W7_neighborP : ∀ P : Fin 8, ∀ e : Fin 2,
    e.val=1 → (2*P.val^e.val)%16=6 → P.val=3 := by decide

theorem W15_neighborP : ∀ P : Fin 8, ∀ e : Fin 2,
    e.val=1 → (2*P.val^e.val)%16=14 → P.val=7 := by decide

-- Square plus neighbor with u even, f even. For u=4,
-- its square root is divisible4 but not8, forcing powers 3,5
-- in the two neighbors; for u>=6 the minus residue7 is impossible.
theorem square_neighbor_mod8 : ∀ a b : Fin 2,
    3^a.val%8≠7 ∧ 5^b.val%8≠7 := by decide

theorem square_neighbor_u4 : ∀ P Q : Fin 2,
    3^P.val%8=3 → 5^Q.val%8=5 →
    P.val=1 ∧ Q.val=1 := by decide

-- W=15 A², X+1=15 S² give the two smooth mixed-Pell
-- solutions when the X left part has d even.
theorem smooth_transfer (P A V S U W N:ℤ)
    (hW:W=15*A^2) (hW1:W-1=2*P*V^2)
    (hN:N=15*S^2) (hN1:N-1=2*P*U^2) (hgt:W<N) :
    15*A^2-2*P*V^2=1 ∧ 15*S^2-2*P*U^2=1 ∧ A≠S := by
  refine ⟨by linarith, by linarith, ?_⟩
  intro h
  rw[h] at hW
  linarith

-- Final odd-u obstruction when d odd:
-- P is positive and Q negative modulo3, but X needs positive.
theorem final_odd_u_conflict : ∀ c d : Fin 2,
    d.val=1 →
    (1^c.val*2^d.val)%3≠1 := by decide

#print axioms e_odd_of_minus
#print axioms f_even_mu_even
#print axioms c_odd_from_characters
#print axioms trace_W_square
#print axioms trace_W15_square
#print axioms square_trace_exception
#print axioms W3_mod16
#print axioms W11_X_parity
#print axioms W5_chars
#print axioms W7_wrong_residue
#print axioms W7_neighborP
#print axioms W15_neighborP
#print axioms square_neighbor_mod8
#print axioms square_neighbor_u4
#print axioms smooth_transfer
#print axioms final_odd_u_conflict

end RightBothCenterGlobal
