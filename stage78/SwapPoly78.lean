import AnyRoot72

namespace Stage78
open Stage72
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- Cleared [2/1] Padé approximation to (1+x)^(-2/u). -/
def swapNum78 (u x : ℤ) := 3*u^2 + 2*u*(u-2)*x + (2-u)*x^2
def swapDen78 (u x : ℤ) := 3*u^2 + 2*u*(u+1)*x

def swapA78 (u : ℤ) := [3*u^2, 2*u*(u-2), 2-u]
def swapB78 (u : ℤ) := [3*u^2, 2*u*(u+1)]

theorem swapIdentity78 (u : ℕ) (x : ℤ)
    (hu : 3≤u) (hu15 : u≤15) (ho : Odd u) :
    x^4 ∣ (1+x)^2 * (swapNum78 u x)^u - (swapDen78 u x)^u := by
  have Htab : ∀ v : Fin 16, 3≤v.val → v.val % 2 = 1 →
      mulTrunc72 4 [1,2,1] (powTrunc72 4 (swapA78 v.val) v.val) =
      powTrunc72 4 (swapB78 v.val) v.val := by decide +kernel
  have h := Htab ⟨u,by omega⟩ hu (Nat.odd_iff.mp ho)
  change mulTrunc72 4 [1,2,1] (powTrunc72 4 (swapA78 u) u) =
    powTrunc72 4 (swapB78 u) u at h
  have H := ((powTruncEval72 4 (swapA78 u) u x).mul_left (eval72 [1,2,1] x)).trans
    (mulTruncEval72 4 [1,2,1] _ x)
  rw [h] at H
  have K := (powTruncEval72 4 (swapB78 u) u x).trans H.symm
  rw [show eval72 [1,2,1] x = (1+x)^2 by simp [eval72]; ring,
      show eval72 (swapA78 u) x = swapNum78 u x by simp [swapA78,eval72,swapNum78]; ring,
      show eval72 (swapB78 u) x = swapDen78 u x by simp [swapB78,eval72,swapDen78]; ring] at K
  exact Int.modEq_iff_dvd.mp K

/-- The selected sign of Z is the one congruent to 1 modulo p^b.
    After swapping variables, the u-th roots agree already modulo p. -/
theorem swapDiv78 (p b c d u : ℕ) (x Y : ℤ) (hp : p.Prime)
    (hpmin : 970000000000000<p) (hb : 0<b) (hd : 4*b≤d)
    (hu : 3≤u) (hu15 : u≤15) (ho : Odd u)
    (hx : (p:ℤ)^b ∣ x) (hY : (p:ℤ) ∣ Y-1)
    (hE : (1+x)^2 * Y^u = 1 + 2^c*(p:ℤ)^d) :
    (p:ℤ)^(4*b) ∣ swapDen78 u x * Y - swapNum78 u x := by
  let A := swapNum78 u x
  let B := swapDen78 u x
  have H : (p:ℤ)^(4*b) ∣ (1+x)^2*A^u - B^u := by
    rw [Nat.mul_comm 4 b, pow_mul]
    exact (pow_dvd_pow_of_dvd hx 4).trans (swapIdentity78 u x hu hu15 ho)
  have he : (B*Y)^u - A^u = A^u * (2^c*(p:ℤ)^d) - Y^u*((1+x)^2*A^u-B^u) := by
    rw [mul_pow]
    linear_combination A^u*hE
  have hpow : (p:ℤ)^(4*b) ∣ (B*Y)^u - A^u := by
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow _ hd) _) _)
      (dvd_mul_of_dvd_right H _)
  have hxp : (x : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
    ((dvd_pow_self _ (by omega : b≠0)).trans hx)
  have hyp := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hY
  rw [Int.cast_sub,Int.cast_one,sub_eq_zero] at hyp
  have ha : (A:ZMod p) = 3*(u:ZMod p)^2 := by simp [A,swapNum78,hxp]
  have hb' : (B:ZMod p) = 3*(u:ZMod p)^2 := by simp [B,swapDen78,hxp]
  have ha0 : (A:ZMod p) ≠ 0 := by
    rw [ha]
    have hpos : 0 < 3*u^2 := by
      have : 0<u := by omega
      positivity
    have Hsmall : 3*u^2<p := by have := Nat.pow_le_pow_left hu15 2; omega
    have hn := Nat.not_dvd_of_pos_of_lt hpos Hsmall
    have hn' : ((3*u^2:ℕ) : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hn
    push_cast at hn'
    exact hn'
  exact arbitraryCancel72 p (4*b) u (B*Y) A hp (by omega) (by omega)
    (by rw [Int.cast_mul,hyp,mul_one,ha,hb']) ha0 hpow

end Stage78
#print axioms Stage78.swapIdentity78
#print axioms Stage78.swapDiv78
