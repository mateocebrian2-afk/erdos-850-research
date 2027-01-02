import Local111

/-! A finite alternative for every reduced rational step, even with losses
in several positions. Only the local alternative can leave X unbounded
without the external height input. -/
namespace Stage111
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110
set_option maxHeartbeats 2300000

theorem global111 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) :
    u≠v ∧
    ((∃ k : ℕ, 31≤k ∧ u*k<v ∧ (v-u*k)*(x+1)^2=k*(v-u) ∧ (x+1)^3=(y+1)*k) ∨
     (∃ p a z : ℕ, p.Prime ∧ 0<a ∧ (u-v+(v-u)).factorization p=2*a ∧
      x+1=p^a*z ∧ ¬p∣z ∧ u*z^2+(v-u)/p^(2*a) ≡ (u-v)/p^(2*a) [MOD p])) := by
  refine ⟨(cube111 hx hxy hs hu hv he).1,?_⟩
  by_cases hd : y+1∣(x+1)^3
  · obtain ⟨k,hk,hk31,_⟩ := smallCenter111 hx hxy hs hd
    have hh : v*(y+1)=u*block95 x+v*(x+1) := by
      conv => lhs;rw [show y+1=(y-x)+(x+1) by omega,mul_add,he]
    have hX : v*(x+1)^2=u*k*(x*(x+2))+k*v := by
      apply Nat.mul_left_cancel (show 0<x+1 by omega)
      unfold block95 at hh
      linarith only [congrArg (fun n : ℕ => k*n) hh,congrArg (fun n : ℕ => v*n) hk]
    have hlt : u*k<v := by
      apply Nat.lt_of_mul_lt_mul_right (a:=x*(x+2))
      linarith only [hX,Nat.mul_lt_mul_of_pos_right (show 1<k by omega) hv]
    have huv := (Nat.le_mul_of_pos_right u (show 0<k by omega)).trans hlt.le
    refine Or.inl ⟨k,hk31,hlt,?_,hk⟩
    rw [Nat.sub_mul,Nat.mul_sub]
    have h1 := Nat.mul_le_mul_right ((x+1)^2) hlt.le
    have h2 := Nat.mul_le_mul_left k huv
    have h3 : v*(x+1)^2+k*u=u*k*(x+1)^2+k*v := by linarith only [hX]
    omega
  exact Or.inr (local111 hx hxy hs hu hv hc he (Or.inr hd))

end Stage111
