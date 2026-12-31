import Normalize39
namespace Quintic850.N39
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 1500000
open Cubic850.N38

def homPoly (n : ℕ) (s : Bool) (S : ℤ) : ℤ[X] :=
  ∑ k ∈ range (n+1), C ((coeff n s k:ℤ)*S^(n-k))*(X-C S)^k

theorem homEval (n : ℕ) (s : Bool) (S T : ℤ) :
    (homPoly n s S).eval T=homogeneous n (coeff n s) (T-S) S := by
  unfold homPoly homogeneous
  simp only [eval_finset_sum,eval_mul,eval_C,eval_pow,eval_sub,eval_X]
  apply sum_congr rfl
  intro k hk
  ring

theorem homMapRaw (n : ℕ) (s : Bool) {S : ℤ} (hS : S≠0) :
    (homPoly n s S).map (Int.castRingHom ℚ) = C ((S:ℚ)^n) *
      ((intZ n s).map (Int.castRingHom ℚ)).comp (C (S:ℚ)⁻¹*X-1) := by
  have H : (S:ℚ)≠0 := by exact_mod_cast hS
  have W : C (S:ℚ)⁻¹*X-1=C (S:ℚ)⁻¹*(X-C (S:ℚ)) := by
    rw [mul_sub,←map_mul,inv_mul_cancel₀ H,map_one]
  unfold homPoly intZ
  simp only [Polynomial.map_sum,Polynomial.map_mul,map_C,Polynomial.map_pow,
    Polynomial.map_sub,map_X,Polynomial.sum_comp,mul_comp,C_comp,pow_comp,X_comp,
    mul_sum,map_natCast,Polynomial.map_natCast,natCast_comp]
  rw [W]
  apply sum_congr rfl
  intro k hk
  have hk' : k≤n := by have := mem_range.mp hk;omega
  simp only [mul_pow,←map_pow]
  have E : (S:ℚ)^n*(S:ℚ)⁻¹^k=(S:ℚ)^(n-k) := by
    have Hpow : (S:ℚ)^n=(S:ℚ)^(n-k)*(S:ℚ)^k := by rw [←pow_add,show n-k+k=n by omega]
    rw [Hpow,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ H),mul_one]
  have E' : C ((S:ℚ)^n)*C (coeff n s k:ℚ)*C ((S:ℚ)⁻¹^k)=
      C ((coeff n s k:ℚ)*(S:ℚ)^(n-k)) := by
    rw [←map_mul,←map_mul]
    congr 1
    rw [mul_comm ((S:ℚ)^n),mul_assoc,E]
  simp only [map_mul,map_pow,map_natCast]
  rw [← C_eq_natCast]
  simp only [←map_pow,←map_mul]
  rw [map_pow (Int.castRingHom ℚ)]
  change C ((coeff n s k:ℚ)*(S:ℚ)^(n-k))*(X-C (S:ℚ))^k =
    C ((S:ℚ)^n)*(C (coeff n s k:ℚ)*(C ((S:ℚ)⁻¹^k)*(X-C (S:ℚ))^k))
  rw [← E']
  ring

theorem homMap (n : ℕ) (s : Bool) {S : ℤ} (hS : S≠0) :
    (homPoly n s S).map (Int.castRingHom ℚ) = C ((D5 n:ℚ)*(S:ℚ)^n) *
      (if s then padeA 5 n else padeB 5 n).comp (C (S:ℚ)⁻¹*X) := by
  rw [homMapRaw n s hS,intZMap,mul_comp,C_comp,←vandermondeShift,comp_assoc,add_comp,X_comp,one_comp,
    sub_add_cancel]
  have E : UPoly ((n:ℚ)+delta s/5) ((n:ℚ)-delta s/5) n =
      (if s then padeA 5 n else padeB 5 n) := by
    cases s
    · simp [delta,padeB_asU,show (n:ℚ)+(-1)/5=n-1/5 by ring,show (n:ℚ)-(-1)/5=n+1/5 by ring]
    · simp [delta,padeA_asU]
  rw [E,←mul_assoc,←map_mul,mul_comm ((S:ℚ)^n)]

/-- Concrete integer normalized quintic Padé congruence, without assuming
    coefficient integrality or normalization. -/
theorem quinticConcrete {n v c : ℕ} {a x T : ℤ} (ha : Odd a) (hx : Odd x)
    (hvc : v≤c) (hck : c≤v*(2*n+1))
    (hanchor : a^5 ≡ T [ZMOD (2:ℤ)^v])
    (hroot : x^5 ≡ T [ZMOD (2:ℤ)^c]) :
    (2:ℤ)^c ∣ a*homogeneous n (coeff n true) (T-a^5) (a^5) -
      x*homogeneous n (coeff n false) (T-a^5) (a^5) := by
  have ha0 : a≠0 := by obtain ⟨i,hi⟩ := ha;omega
  have hS : a^5≠0 := pow_ne_zero _ ha0
  have hA := homMap n true hS
  have hB := homMap n false hS
  simp only [Int.cast_pow,if_true,Bool.false_eq_true,if_false] at hA hB
  have H := normalizedAnchor (homPoly n true (a^5)) (homPoly n false (a^5))
    (m:=5) (by decide) (by decide) ha hx ((D5 n:ℚ)*((a:ℚ)^5)^n) hA hB
    hvc hck hanchor hroot
  simpa only [homEval] using H

end
end Quintic850.N39
#print axioms Quintic850.N39.homMap
#print axioms Quintic850.N39.quinticConcrete
