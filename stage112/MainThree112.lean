import SlowThree112
import FastThree112

/-! A rank-free local condition with the full binary square test.
The complementary finite branch has a stronger cutoff for even X. -/
namespace Stage112
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111
set_option maxHeartbeats 2300000

theorem globalThree112 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    u≠v ∧
    ((∃ k : ℕ, 124≤k ∧ u*k<4*v ∧ (4*v-u*k)*(x+1)^2=k*(v-u) ∧
      4*(x+1)^3=(y+1)*k ∧ (4∣k ∨ 1159≤k)) ∨
     (∃ p a z : ℕ, p.Prime ∧ 0<a ∧ (u-v+(v-u)).factorization p=2*a ∧
      x+1=p^a*z ∧ ¬p∣z ∧ u*z^2+(v-u)/p^(2*a) ≡ (u-v)/p^(2*a) [MOD p^(if p=2 then 3 else 1)])) := by
  refine ⟨(cube111 hx hxy hs hu hv he).1,?_⟩
  by_cases hd : y+1∣4*(x+1)^3
  · obtain ⟨k,hk124,hk,halt,_⟩ := slowThree112 hx hxy hs hd
    have hh : v*(y+1)=u*block95 x+v*(x+1) := by
      conv => lhs;rw [show y+1=(y-x)+(x+1) by omega,mul_add,he]
    have hX : 4*v*(x+1)^2=u*k*(x*(x+2))+k*v := by
      apply Nat.mul_left_cancel (show 0<x+1 by omega)
      unfold block95 at hh
      linarith only [congrArg (fun n : ℕ => k*n) hh,congrArg (fun n : ℕ => v*n) hk]
    have hlt : u*k<4*v := by
      apply Nat.lt_of_mul_lt_mul_right (a:=x*(x+2))
      linarith only [hX,Nat.mul_lt_mul_of_pos_right (show 4<k by omega) hv]
    have huv : u≤v := by
      have := Nat.mul_le_mul_left u (show 4≤k by omega)
      omega
    refine Or.inl ⟨k,hk124,hlt,?_,hk,halt⟩
    rw [Nat.sub_mul,Nat.mul_sub]
    have h1 := Nat.mul_le_mul_right ((x+1)^2) hlt.le
    have h2 := Nat.mul_le_mul_left k huv
    have h3 : 4*v*(x+1)^2+k*u=u*k*(x+1)^2+k*v := by linarith only [hX]
    omega
  exact Or.inr (fastThree112 hx hxy hs hu hv hc he hd)

end Stage112
