import OrderOdd108

/-! Growth at both endpoints, with no bound assumed on the base or exponents. -/
namespace Stage108
open Stage95 Stage96 Stage98 Stage106 Stage107
set_option maxHeartbeats 1500000

private theorem squeezeOdd108 (K n : ℕ) :
    K*(K+3)^n ≤ K^(n+1)+3*n*(K+3)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (K+3),pow_succ K (n+1)]
    linarith only [Nat.mul_le_mul_right K ih,show 0≤(K+3)^n by positivity,
      show 0≤n*(K+3)^n by positivity]

private theorem roomOdd108 (n : ℕ) : 6*n ≤ 2^(n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ 2 (n+2)]
    cases n with
    | zero => decide
    | succ n => omega

theorem sizeOdd108 {K n : ℕ} (hn : 2^(n+2)≤K) :
    2*(2+2*(K+2))^n ≤ K^(n+1) := by
  have hk : 0<K := (by positivity : 0<2^(n+2)).trans_le hn
  have h : 6*n≤K := (roomOdd108 n).trans hn
  have hh : (K+3)^n≤2*K^n := by
    apply Nat.le_of_mul_le_mul_left _ hk
    have hh := squeezeOdd108 K n
    rw [pow_succ] at hh
    linarith only [hh,Nat.mul_le_mul_right ((K+3)^n) h]
  rw [show 2+2*(K+2)=2*(K+3) by ring,mul_pow,pow_succ]
  rw [pow_add] at hn
  linarith only [Nat.mul_le_mul_left (2^n) hh,Nat.mul_le_mul_right (K^n) hn]

theorem sidesOdd108 {x y T K q a b n : ℕ} (hx : 0<x) (hxy : x<y)
    (ht : 2*(y-x)=T*block95 x) (ht' : T=K+2) (hk : K=q^a)
    (hq : 1<q) (ho : ¬2∣K) (ha : 0<a) (hb : 0<b)
    (hB : y+1=(x+1)*q^b) (hn : 2^(n+2)≤K) :
    (x+2)*(2+2*T)^n < y+2 ∧ K^(n+1)<q^b := by
  have h : 2*y=2*x+T*(x*(x+1)*(x+2)) := by unfold block95 at ht;omega
  have he : 2*q^b+K=(K+2)*(x+1)^2 := by
    apply Nat.mul_left_cancel (show 0<x+1 by omega)
    rw [ht'] at h
    linarith only [h,hB]
  have hu := centralPowerOdd108 (n:=n+1) hk rfl hq ho ha hb he hn
  have hv := sizeOdd108 hn
  rw [←ht'] at hv
  refine ⟨?_,hu⟩
  have hh := Nat.mul_lt_mul_of_pos_left (hv.trans_lt hu) (by omega : 0<x+1)
  linarith only [hh,hB,show 0≤x*(2+2*T)^n by positivity]

end Stage108
