import Contrast113
import Mathlib.Data.ZMod.Basic

/-! Six signed eliminations on the full numerator moduli, without division. -/
namespace Stage114
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113
set_option maxHeartbeats 2000000

def formReverse114 (i j n d : ℕ) :=
  if i=1 then (n-d)^2
  else if j=1 then (n-d)*(2*n+d) else 2*(n-d)*(n+2*d)

theorem polyReverse114 {x y u v i j m n d : ℕ}
    (hi : i≤2) (hj : j≤2) (hne : i≠j) (hd : d≤n)
    (hy : m∣y+i) (hz : m∣poly112 x u v i)
    (he : (x+j)*n=(y+j)*d) :
    u*formReverse114 i j n d+(if i=1 then v else 0)*n^2 ≡
      (if i=1 then u else 2*u+v)*n^2 [MOD m] := by
  have hh : ((x:ZMod m)+i)*n+((j:ZMod m)-i)*(n-d:ZMod m)=0 := by
    have h1 := (ZMod.natCast_eq_zero_iff _ _).mpr hy
    have h2 := congrArg (fun z : ℕ => (z:ZMod m)) he
    push_cast at h1 h2
    linear_combination h2 + d*h1
  have hp := (ZMod.natCast_eq_zero_iff _ _).mpr hz
  rw [← ZMod.natCast_eq_natCast_iff]
  have hc : i=0 ∧ j=1 ∨ i=0 ∧ j=2 ∨ i=1 ∧ j=0 ∨ i=1 ∧ j=2 ∨ i=2 ∧ j=0 ∨ i=2 ∧ j=1 := by omega
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [formReverse114,poly112,Nat.cast_sub hd] at hh hp ⊢
  · linear_combination -(n:ZMod m)^2*hp + u*(x*n-(n-d)+3*n:ZMod m)*hh
  · linear_combination -(n:ZMod m)^2*hp + u*(x*n-2*(n-d)+3*n:ZMod m)*hh
  · linear_combination (n:ZMod m)^2*hp - u*((x+1)*n+(n-d):ZMod m)*hh
  · linear_combination (n:ZMod m)^2*hp - u*((x+1)*n-(n-d):ZMod m)*hh
  · linear_combination -(n:ZMod m)^2*hp + u*((x+2)*n+2*(n-d)-3*n:ZMod m)*hh
  · linear_combination -(n:ZMod m)^2*hp + u*((x+2)*n+(n-d)-3*n:ZMod m)*hh

end Stage114
