import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace LastTwoPartitions

-- K M = 3n + J and ell | JM - 2 give a small exact resultant.
theorem bounded_resultant (M J K n ell : ℤ)
    (he : ell=2*n+1) (hk : K*M=3*n+J)
    (hd : ell ∣ J*M-2) : ell ∣ 2*J*J-3*J-4*K := by
  obtain ⟨q,hq⟩ := hd
  refine ⟨2*K*q-3*J, ?_⟩
  calc
    2*J*J-3*J-4*K = 2*K*(J*M-2)-3*J*ell := by
      rw [he]
      nlinarith [congrArg (fun x : ℤ => 2*J*x) hk]
    _ = ell*(2*K*q-3*J) := by rw [hq]; ring

theorem bounded_resultant_nonzero (J K : ℤ) (hJ : J % 2 = 1) :
    2*J*J-3*J-4*K ≠ 0 := by
  intro h
  have hh : 2*(J*J)-3*J-4*K = 0 := by nlinarith
  omega

def pass (v J K : ℕ) : Bool :=
  let M := 2^v
  let r := 3*M-1
  let C := (1+J*M)/3
  let n := (K*M-J)/3
  let ell := 2*n+1
  decide ((1+J*M)%3=0 ∧ J<K*M ∧ (K*M-J)%3=0 ∧
    5≤n ∧ n%4=1 ∧ ell≤13160 ∧ C<9*r ∧ C%8=3 ∧
    C≠r ∧ C≠3 ∧ (C-1)%(2*ell)=0)

-- The 12*40*30 grid has exactly the indicated possible triple.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounded_grid : ∀ (v : Fin 12) (j : Fin 40) (k : Fin 30),
    pass (v.val+3) (2*j.val+1) (k.val+1) = true →
    v.val=0 ∧ j.val=12 ∧ k.val=4 := by
  intro v j k
  fin_cases v <;> revert j k <;> decide

theorem grid_survivor : pass 3 25 5 = true := by decide

theorem last_same_position (h : ℕ) : (2 : ℕ)^h ≠ 23^5+3*67 := by
  intro he
  by_cases hh : h≤22
  · have hle : (2 : ℕ)^h ≤ 2^22 := Nat.pow_le_pow_right (by decide) hh
    rw [he] at hle
    norm_num at hle
  · have hge : (2 : ℕ)^23 ≤ 2^h := Nat.pow_le_pow_right (by decide) (by omega)
    rw [he] at hge
    norm_num at hge

-- Exact final center identity, z = t^(j-1).
theorem center_identity (r R C s t z : ℤ)
    (hR : 2*R=3*C*s-t) (hS : s=z+6*r*C)
    (hX : s*t*z=2*r*R^2+1) :
    (2*t-9*r*C^2)*s^2 = 6*r*C*s*t+r*t^2+2 := by
  have hSq : 4*R^2=(3*C*s-t)^2 := by
    rw [← hR]
    ring
  have hz : z=s-6*r*C := by nlinarith
  rw [hz] at hX
  nlinarith [congrArg (fun x : ℤ => r*x) hSq]

theorem power_bound_n : (23 : ℕ)^6 > 2^21 := by decide
theorem power_bound_d : (23 : ℕ)^2 > 512 := by decide
theorem power_bound_r : (1449 : ℕ)^2 > 8^7 := by decide

def Q (r : ℕ) : ℕ := (r^19+1)/(r+1)

theorem final_q_residues :
    Q 23 % 29 = 18 ∧ Q 47 % 29 = 13 ∧ Q 95 % 29 = 10 ∧
    Q 191 % 43 = 39 ∧ Q 383 % 29 = 9 ∧ Q 767 % 29 = 15 := by decide

theorem no_seventh_29 : ∀ z : Fin 29,
    z^7 ≠ 18 ∧ z^7 ≠ 13 ∧ z^7 ≠ 10 ∧ z^7 ≠ 9 ∧ z^7 ≠ 15 := by decide

theorem no_seventh_43 : ∀ z : Fin 43, z^7 ≠ 39 := by decide

#print axioms bounded_resultant
#print axioms bounded_resultant_nonzero
#print axioms bounded_grid
#print axioms grid_survivor
#print axioms last_same_position
#print axioms center_identity
#print axioms power_bound_n
#print axioms power_bound_d
#print axioms power_bound_r
#print axioms final_q_residues
#print axioms no_seventh_29
#print axioms no_seventh_43

end LastTwoPartitions
