import Mathlib.Tactic
import Mathlib.Data.Nat.ModEq

namespace Stage83
set_option maxHeartbeats 1300000

/-- Split the odd power u as 1 plus an even exponent. The signed
    half-period selects K+1, the factor divisible by 4. -/
theorem square83 {p a b d T u : ℕ} (ha : 5≤a) (ht : T%8=6) (hu : Odd u)
    (hs : p^b ∣ 3^(T/2)+1)
    (he : 3^T*(1+2^a*p^b)^u=8*p^d+1) :
    let Y := 1+2^a*p^b
    let K := 3^(T/2)*Y^(u/2)
    K%16=11 ∧ p^b ∣ K+1 ∧ Y*K^2=8*p^d+1 := by
  let Y := 1+2^a*p^b
  let K := 3^(T/2)*Y^(u/2)
  have hy {m : ℕ} (hd : m∣2^a*p^b) : Y^(u/2) ≡ 1 [MOD m] := by
    have h : Y ≡ 1 [MOD m] :=
      (Nat.modEq_iff_dvd' (show 1≤Y by unfold Y; omega)).mpr (by
        unfold Y; rw [Nat.add_sub_cancel_left]; exact hd) |>.symm
    simpa using h.pow (u/2)
  have hk {m : ℕ} (hd : m∣2^a*p^b) : K ≡ 3^(T/2) [MOD m] := by
    simpa [K] using (hy hd).mul_left (3^(T/2))
  refine ⟨?_,?_,?_⟩
  · have hh := hk (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 4≤a by omega)) _)
    have h3 := (show 3^3 ≡ 11 [MOD 16] by decide).mul
      ((show 3^4 ≡ 1 [MOD 16] by decide).pow (T/8))
    rw [one_pow,mul_one,←pow_mul,←pow_add,show 3+4*(T/8)=T/2 by omega] at h3
    exact hh.trans h3
  · exact Nat.modEq_zero_iff_dvd.mp (((hk (dvd_mul_left _ _)).add_right 1).trans
      (Nat.modEq_zero_iff_dvd.mpr hs))
  · change Y*K^2=8*p^d+1
    rw [←he]
    change Y*(3^(T/2)*Y^(u/2))^2=3^T*Y^u
    have ho := Nat.odd_iff.mp hu
    rw [mul_pow,←pow_mul,←pow_mul,show T/2*2=T by omega,mul_left_comm,←pow_succ',
      show u/2*2+1=u by omega]

end Stage83
#print axioms Stage83.square83
