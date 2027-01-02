import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace RightOneExternalClosure

-- Small residue consequences in the structural reduction.
theorem n_even_forces_u_even : ∀ Q : Fin 5, ∀ n u : Fin 4,
    Q.val≠0 → n.val%2=0 →
    Q.val^n.val%5=2^u.val%5 → u.val%2=0 := by decide

theorem q_one_mod4 : ∀ Q : Fin 4, ∀ n : Fin 2,
    Q.val%2=1 → n.val=1 → Q.val^n.val%4=1 → Q.val=1 := by decide

theorem q_five_order_obstruction : ∀ w : Fin 4,
    w.val%2=1 → 2^w.val%5≠1 ∧ 2^w.val%5≠4 := by decide

theorem P_residue_and_parity : ∀ P : Fin 8, ∀ c : Fin 2,
    P.val%2=1 → P.val^c.val%8=7 →
    P.val=7 ∧ c.val=1 := by decide

theorem W_trace_squareclasses : ∀ H J : Fin 2,
    (3^H.val*5^J.val)%8=1 → H.val=0 ∧ J.val=0 := by decide

theorem W_trace_squareclass15 : ∀ H J : Fin 2,
    (3^H.val*5^J.val)%8=7 → H.val=1 ∧ J.val=1 := by decide

theorem f_odd_if_u_odd : ∀ Q : Fin 5, ∀ u mu f n : Fin 4,
    (u.val%2=1) → (mu.val%2=1) → (n.val%2=1) →
    Q.val^n.val%5=2^u.val%5 →
    (2^mu.val*Q.val^f.val)%5=1 →
    f.val%2=1 := by decide

theorem mu_even_if_u_even : ∀ Q : Fin 5, ∀ u mu f n : Fin 4,
    (u.val%2=0) → (n.val%2=1) →
    Q.val^n.val%5=2^u.val%5 →
    (2^mu.val*Q.val^f.val)%5=1 →
    mu.val%2=0 := by decide

theorem W225_exception :
    ((225^2+1)/2:ℕ)=17*1489 ∧ 113-1=16*7 := by decide

-- Odd-coordinate quotient polynomial, indexed by k=(N-1)/2.
-- The recurrence follows from the Chebyshev addition identity.
def ratio {R : Type*} [Ring R] (T : R) : ℕ → R
  | 0 => 1
  | 1 => 4*T-3
  | k+2 => (4*T-2)*ratio T (k+1)-ratio T k

theorem ratio_growth (T:ℤ) (hT:15≤T) (k:ℕ) :
    1≤ratio T k ∧ ratio T k<ratio T (k+1) := by
  induction k with
  | zero =>
    change 1≤(1:ℤ) ∧ 1<4*T-3
    omega
  | succ k ih =>
    rcases ih with ⟨h0,h1⟩
    have hpos : 0≤ratio T (k+1) := by omega
    have hp := mul_nonneg (show 0≤4*T-4 by omega) hpos
    have heq : ratio T (k+2)=(4*T-2)*ratio T (k+1)-ratio T k := rfl
    constructor
    · omega
    · nlinarith only [hp,h1,heq]

theorem ratio_gt_one (T:ℤ) (hT:15≤T) (k:ℕ) (hk:0<k) :
    1<ratio T k := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨h0,h1⟩ := ratio_growth T hT k
    omega

-- Constant term in the quotient polynomial, at T=0, for every index.
theorem ratio_zero_pair (R : Type*) [CommRing R] (k:ℕ) :
    ratio (0:R) (2*k)=(4*(k:R)+1) ∧
    ratio (0:R) (2*k+1)= -(4*(k:R)+3) := by
  induction k with
  | zero => norm_num [ratio]
  | succ k ih =>
    rcases ih with ⟨h0,h1⟩
    have ha : ratio (0:R) (2*(k+1)) =
        (-2:R)*ratio (0:R) (2*k+1)-ratio (0:R) (2*k) := by
      rw[show 2*(k+1)=2*k+2 by omega,ratio]
      ring
    have hb : ratio (0:R) (2*(k+1)+1) =
        (-2:R)*ratio (0:R) (2*(k+1))-ratio (0:R) (2*k+1) := by
      calc
        ratio (0:R) (2*(k+1)+1) = ratio (0:R) ((2*k+1)+2) := by
          congr 1 <;> omega
        _ = (-2:R)*ratio (0:R) ((2*k+1)+1)-ratio (0:R) (2*k+1) := by
          rw[ratio]
          ring
        _ = (-2:R)*ratio (0:R) (2*(k+1))-ratio (0:R) (2*k+1) := by
          rw[show (2*k+1)+1=2*(k+1) by omega]
    have ha' : ratio (0:R) (2*(k+1))=4*((k+1:ℕ):R)+1 := by
      rw[ha,h0,h1,Nat.cast_succ]
      ring
    constructor
    · exact ha'
    · rw[hb,ha',h1,Nat.cast_succ]
      ring

-- The two small-index quotients and their strictly non-3,5 factors.
theorem ratio_three (x:ℤ) :
    ratio (15*x^2) 1=3*(20*x^2-1) := by
  simp [ratio]
  ring

theorem ratio_five (x:ℤ) :
    ratio (15*x^2) 2=5*(720*x^4-60*x^2+1) := by
  norm_num [ratio]
  ring

theorem factor_three_gt (x:ℤ) (hx:1≤x) : 1<20*x^2-1 := by
  have hh : 1≤x^2 := by
    have hp := mul_nonneg (show 0≤x-1 by omega) (show 0≤x+1 by omega)
    nlinarith only [hp]
  nlinarith only [hh]

theorem factor_five_gt (x:ℤ) (hx:1≤x) : 1<720*x^4-60*x^2+1 := by
  have hh : 1≤x^2 := by
    have hp := mul_nonneg (show 0≤x-1 by omega) (show 0≤x+1 by omega)
    nlinarith only [hp]
  have hxpos : 0<x := by omega
  have hp := mul_pos (show 0<60*x^2 by positivity) (show 0<12*x^2-1 by omega)
  nlinarith only [hp]

theorem factor_three_mod3 : ∀ x : Fin 3,
    (20*x.val^2+2)%3≠0 := by decide

theorem factor_three_mod5 : ∀ x : Fin 5,
    (20*x.val^2+4)%5=4 := by decide

theorem factor_five_mod15 : ∀ x : Fin 15,
    (720*x.val^4+15-60*x.val^2%15+1)%15=1 := by decide

def Smooth35 (N:ℕ) : Prop :=
  ∀ p:ℕ, Nat.Prime p → p∣N → p=3 ∨ p=5

theorem smooth_divisor (N D:ℕ) (hs:Smooth35 N) (hd:D∣N) :
    Smooth35 D := by
  intro p hp hpd
  exact hs p hp (dvd_trans hpd hd)

theorem nontrivial_smooth_divisor (N D:ℕ) (hs:Smooth35 N) (hd:D∣N)
    (hD:1<D) : 3∣D ∨ 5∣D := by
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show D≠1 by omega)
  rcases hs p hp (dvd_trans hpd hd) with h|h
  · left
    rwa[←h]
  · right
    rwa[←h]

-- General all-index obstruction: the explicit identity F_m | F_n (m|n)
-- gives divisibility by the forbidden low-degree factor. Constant-term
-- congruences give hmod3/hmod5 when the index is coprime to 15.
theorem smooth_ratio_index_one (n F A B : ℕ)
    (hn:0<n) (hs:Smooth35 F)
    (hA:1<A) (hB:1<B) (hA3:¬3∣A) (hA5:¬5∣A)
    (hB3:¬3∣B) (hB5:¬5∣B)
    (hdiv3:3∣n → A∣F) (hdiv5:5∣n → B∣F)
    (hmod3:¬3∣n → ¬3∣F) (hmod5:¬5∣n → ¬5∣F)
    (hgrowth:1<n → 1<F) : n=1 := by
  have hn3 : ¬3∣n := by
    intro hp
    rcases nontrivial_smooth_divisor F A hs (hdiv3 hp) hA with h|h
    · exact hA3 h
    · exact hA5 h
  have hn5 : ¬5∣n := by
    intro hp
    rcases nontrivial_smooth_divisor F B hs (hdiv5 hp) hB with h|h
    · exact hB3 h
    · exact hB5 h
  by_contra hn1
  have hF := hgrowth (by omega)
  rcases nontrivial_smooth_divisor F F hs (dvd_refl F) hF with h|h
  · exact hmod3 hn3 h
  · exact hmod5 hn5 h

-- Exact squareclass transfer, with the smooth Pell-coordinate uniqueness
-- statement as an explicit hypothesis, not a new Lean axiom.
theorem two_smooth_solutions (P A V S U W N : ℤ)
    (hA:0<A) (hV:0<V) (hS:0<S) (hU:0<U)
    (hW:W=15*A^2) (hW1:W-1=2*P*V^2)
    (hN:N=15*S^2) (hN1:N-1=2*P*U^2) (hgt:W<N)
    (hAS:Smooth35 A.toNat) (hSS:Smooth35 S.toNat)
    (unique:∀ x1 y1 x2 y2:ℤ,0<x1→0<y1→0<x2→0<y2→
        Smooth35 x1.toNat → Smooth35 x2.toNat →
        15*x1^2-2*P*y1^2=1 → 15*x2^2-2*P*y2^2=1 → x1=x2) : False := by
  have h1:15*A^2-2*P*V^2=1 := by linarith
  have h2:15*S^2-2*P*U^2=1 := by linarith
  have hh := unique A V S U hA hV hS hU hAS hSS h1 h2
  rw[hh] at hW
  linarith

#print axioms n_even_forces_u_even
#print axioms q_one_mod4
#print axioms q_five_order_obstruction
#print axioms P_residue_and_parity
#print axioms W_trace_squareclasses
#print axioms W_trace_squareclass15
#print axioms f_odd_if_u_odd
#print axioms mu_even_if_u_even
#print axioms W225_exception
#print axioms ratio_growth
#print axioms ratio_gt_one
#print axioms ratio_zero_pair
#print axioms ratio_three
#print axioms ratio_five
#print axioms factor_three_gt
#print axioms factor_five_gt
#print axioms factor_three_mod3
#print axioms factor_three_mod5
#print axioms factor_five_mod15
#print axioms smooth_divisor
#print axioms nontrivial_smooth_divisor
#print axioms smooth_ratio_index_one
#print axioms two_smooth_solutions

end RightOneExternalClosure
