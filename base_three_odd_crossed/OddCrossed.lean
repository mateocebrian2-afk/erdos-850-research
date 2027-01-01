import Mathlib.Tactic
import Mathlib.Data.Int.Basic

namespace OddCrossed

theorem common_identity (A F S T P W : ℤ)
    (h1 : 3*W=4*A-F) (h2 : S-T=6*P) (h3 : W*T=2*P*F-1) :
    S*F-4*A*T=3 := by
  nlinarith [congrArg (fun x : ℤ => x*T) h1,
    congrArg (fun x : ℤ => x*F) h2]

def select (p : Fin 24) (b : Bool) : Fin 24 := if b then p else 1

theorem minus_factor_residue : ∀ a b c : Bool,
    select 3 a * select 7 b * select 7 c = 1 →
    a=false ∧ b=c := by decide

theorem gap_identity (P Q z G : ℤ)
    (h1 : 3*P+1=4*G*z^2)
    (h2 : 3*Q+1=G*(2*z-1)^2) :
    3*Q-3*(P-Q)*(z-1)=G*z-1 := by
  have hp : 3*(P-Q)=G*(4*z-1) := by nlinarith
  nlinarith [congrArg (fun x : ℤ => x*(z-1)) hp]

theorem gap_small (P Q z G : ℤ)
    (h1 : 3*P+1=4*G*z^2)
    (h2 : 3*Q+1=G*(2*z-1)^2)
    (hG : 1 < G*z) :
    (P-Q)*(z-1)<Q := by
  have h := gap_identity P Q z G h1 h2
  nlinarith

theorem base_log_comparison : (3 : ℕ)^100 > 4800*800^14 := by decide
theorem ratio_log_comparison : (51 : ℕ)^14 < 9*50^14 := by decide

def maxOddExp (N : ℕ) : ℕ :=
  let v := Nat.log2 (3^N)
  if v%2=0 then v-1 else v

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_gap_grid : ∀ i : Fin 49,
    let N := 8*(i.val+1)
    let u := maxOddExp N
    u%2=1 ∧ 2^u<3^N ∧ 3^N<2^(u+2) ∧
    2*2^u≤(3^N-2^u)*(3^(N/4)-2) := by decide

-- A larger odd power of two is the strongest possible test.
theorem compare_gap (P Q Qmax K : ℕ)
    (hq : Q≤Qmax) (hqp : Qmax≤P)
    (h : 2*Qmax≤(P-Qmax)*K) :
    2*Q≤(P-Q)*K := by
  have hs : P-Qmax≤P-Q := by omega
  calc
    2*Q ≤ 2*Qmax := Nat.mul_le_mul_left 2 hq
    _ ≤ (P-Qmax)*K := h
    _ ≤ (P-Q)*K := Nat.mul_le_mul_right K hs

#print axioms common_identity
#print axioms minus_factor_residue
#print axioms gap_identity
#print axioms gap_small
#print axioms base_log_comparison
#print axioms ratio_log_comparison
#print axioms finite_gap_grid
#print axioms compare_gap

end OddCrossed
