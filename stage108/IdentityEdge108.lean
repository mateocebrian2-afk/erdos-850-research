import RowsSymbol107
import Center107

/-! Simultaneous compression by the gcd of T+1 and x(x+2). -/
namespace Stage108
open Stage95 Stage98 Stage106 Stage107
set_option maxHeartbeats 2400000

theorem identityEdge108 {x t G U V A B C : ℕ}
    (hE : t+1=G*U) (hH : x*(x+2)=G*V)
    (hA : 2*A=2+t*(x+1)*(x+2)) (hC : 2*C=2+t*(x+1)*x)
    (hB : 2*B+t=t*(x+1)^2+2) :
    ∃ Z : ℕ, 4*(A*C)=G*Z ∧
      Z+3*V+2*G^2*U*V^2=4*U+G*V*(2*U+V)+G^2*V*U^2+G^3*U^2*V^2 ∧
      2*V*B+(2*U+V)*(x+1)^2=U+3*V+U*(x+1)^4 := by
  have hh : (x+1)^2=G*V+1 := by linarith only [hH]
  have h : 4*(A*C) = 4*(t+1)+t*(x*(x+2))*(4+t*(x+1)^2) := by
    rw [show 4*(A*C)=2*A*(2*C) by ring,hA,hC]
    ring
  rw [hE,hH,hh] at h
  let Z := 4*U+t*V*(4+t*(G*V+1))
  refine ⟨Z,by rw [h];unfold Z;ring,?_,?_⟩
  · unfold Z
    have hz : (t+1)^2=(G*U)^2 := congrArg (·^2) hE
    linarith only [congrArg (· * V*(G*V+1)) hz,
      congrArg (· * V) hE,congrArg (· * (G*V^2)) hE]
  rw [hh] at hB
  have hB' : 2*B+G*V=G^2*U*V+2 := by
    linarith only [hB,congrArg (· * (G*V)) hE]
  rw [show (x+1)^4=((x+1)^2)^2 by ring,hh]
  linarith only [congrArg (· * V) hB']

theorem normalizeEdge108 {x t : ℕ} (hx : 0<x) :
    ∃ G U V : ℕ, 0<G ∧ 0<U ∧ 0<V ∧ G=(t+1).gcd (x*(x+2)) ∧
      t+1=G*U ∧ x*(x+2)=G*V ∧ U.Coprime V := by
  let G := (t+1).gcd (x*(x+2))
  have hg : 0<G := Nat.gcd_pos_of_pos_left _ (by omega)
  have he := Nat.mul_div_cancel' (Nat.gcd_dvd_left (t+1) (x*(x+2)))
  have hh := Nat.mul_div_cancel' (Nat.gcd_dvd_right (t+1) (x*(x+2)))
  refine ⟨G, (t+1)/G, (x*(x+2))/G,hg,?_,?_,rfl,he.symm,hh.symm,Nat.coprime_div_gcd_div_gcd hg⟩
  · exact Nat.pos_of_mul_pos_right (b:=G) (by unfold G;rw [mul_comm,he];omega)
  exact Nat.pos_of_mul_pos_right (b:=G) (by unfold G;rw [mul_comm,hh];positivity)

end Stage108
