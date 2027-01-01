import Exact98

/-! A uniform subpower bound, without a hypothesis on the number of primes. -/
namespace Stage98
open Stage95
set_option maxHeartbeats 1500000

theorem dyadicBound98 {X r : ℕ} (hx : 0<X) (hr : 0<r) :
    ∃ U : ℕ, 0<U ∧ X≤U^r ∧ U^r≤2^r*X ∧ Nat.log 2 X+1≤r*U := by
  let L := Nat.log 2 X
  let a := L/r+1
  have ha : L<a*r := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)
  have hb : a*r≤r+L := by
    unfold a
    rw [add_mul,one_mul,add_comm]
    exact Nat.add_le_add_left (Nat.div_mul_le_self L r) _
  refine ⟨2^a,by positivity,?_,?_,?_⟩
  · rw [←pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1<2) X).le.trans
      (Nat.pow_le_pow_right (by decide) ha)
  · rw [←pow_mul]
    apply (Nat.pow_le_pow_right (by decide : 0<2) hb).trans
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hx.ne')
  · rw [mul_comm r]
    exact (show L+1≤a*r from ha).trans
      (Nat.mul_le_mul_right r (Nat.lt_two_pow_self (n:=a)).le)

def coeff98 (r : ℕ) := 36*r*(r^(r^r))^2
def constant98 (n : ℕ) := (coeff98 (5*n))^n*2^(5*n)

theorem subpower98 {y F n : ℕ} (hy : 0<y) (hf : 0<F) (hn : 0<n) :
    ∃ k, primePower98 k ∧ k^n≤constant98 n*(y+2) ∧ separate98 (all98 y F) k := by
  let r := 5*n
  have hr : 0<r := by unfold r; omega
  obtain ⟨U,hp,hu,hv,hl⟩ := dyadicBound98 (by omega : 0<y+2) hr
  obtain ⟨k,hk,hb,hs⟩ := cardExact98 y F
  have hc := allBound98 hy hf hr hu
  have ht := Nat.mul_le_mul hl (Nat.pow_le_pow_left hc 2)
  have hz : 0<r*U*(3*r^(r^r)*U^2)^2 := by positivity
  have hw : k≤coeff98 r*U^5 := by
    calc
      _ ≤ 4*(r*U*(3*r^(r^r)*U^2)^2) := by omega
      _ = _ := by unfold coeff98; ring
  refine ⟨k,hk,(Nat.pow_le_pow_left hw n).trans ?_,hs⟩
  rw [mul_pow,←pow_mul,constant98,mul_assoc]
  exact Nat.mul_le_mul_left _ hv

theorem upperExact98 {y n : ℕ} (hy : 0<y) (hn : 0<n) :
    ∃ k, primePower98 k ∧ k^n≤constant98 n*(y+2) ∧
      separate98 (all98 y (upperRad95 y)) k ∧
      ((∃ x, match98 x y) ↔ joint98 y (upperRad95 y) k) := by
  obtain ⟨k,hk,hb,hs⟩ := subpower98 hy (radPos98 hy) hn
  exact ⟨k,hk,hb,hs,(commonIff98 hy).trans (syncIff98 hs)⟩

end Stage98
