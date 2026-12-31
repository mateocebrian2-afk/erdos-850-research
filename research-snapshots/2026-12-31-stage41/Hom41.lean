import Normalize41
namespace Erdos850.N41
open Finset Polynomial
noncomputable section
set_option maxHeartbeats 1500000
open Cubic850.N38 Quintic850.N39 Erdos850.N40

def primeHomPoly (p n : ℕ) (s : Bool) (S : ℤ) : ℤ[X] :=
  ∑ k ∈ range (n+1), C ((primeCoeff p n s k:ℤ)*S^(n-k))*(X-C S)^k

theorem primeHomEval (p n : ℕ) (s : Bool) (S T : ℤ) :
    (primeHomPoly p n s S).eval T=homogeneous n (primeCoeff p n s) (T-S) S := by
  unfold primeHomPoly homogeneous
  simp only [eval_finset_sum,eval_mul,eval_C,eval_pow,eval_sub,eval_X]
  apply sum_congr rfl
  intro k hk
  ring

theorem primeHomMapRaw (p n : ℕ) (s : Bool) {S : ℤ} (hS : S≠0) :
    (primeHomPoly p n s S).map (Int.castRingHom ℚ) = C ((S:ℚ)^n) *
      ((primeIntZ p n s).map (Int.castRingHom ℚ)).comp (C (S:ℚ)⁻¹*X-1) := by
  have H : (S:ℚ)≠0 := by exact_mod_cast hS
  have W : C (S:ℚ)⁻¹*X-1=C (S:ℚ)⁻¹*(X-C (S:ℚ)) := by
    rw [mul_sub,←map_mul,inv_mul_cancel₀ H,map_one]
  unfold primeHomPoly primeIntZ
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
  have E' : C ((S:ℚ)^n)*C (primeCoeff p n s k:ℚ)*C ((S:ℚ)⁻¹^k)=
      C ((primeCoeff p n s k:ℚ)*(S:ℚ)^(n-k)) := by
    rw [←map_mul,←map_mul]
    congr 1
    rw [mul_comm ((S:ℚ)^n),mul_assoc,E]
  simp only [map_mul,map_pow,map_natCast]
  rw [← C_eq_natCast]
  simp only [←map_pow,←map_mul]
  rw [map_pow (Int.castRingHom ℚ)]
  change C ((primeCoeff p n s k:ℚ)*(S:ℚ)^(n-k))*(X-C (S:ℚ))^k =
    C ((S:ℚ)^n)*(C (primeCoeff p n s k:ℚ)*(C ((S:ℚ)⁻¹^k)*(X-C (S:ℚ))^k))
  rw [← E']
  ring

theorem primeHomMap {p : ℕ} (hp : p.Prime) (n : ℕ) (s : Bool) {S : ℤ} (hS : S≠0) :
    (primeHomPoly p n s S).map (Int.castRingHom ℚ) = C ((primeD p n:ℚ)*(S:ℚ)^n) *
      (if s then padeA p n else padeB p n).comp (C (S:ℚ)⁻¹*X) := by
  rw [primeHomMapRaw p n s hS,primeIntZMap hp,mul_comp,C_comp,←vandermondeShift,comp_assoc,add_comp,X_comp,one_comp,
    sub_add_cancel]
  have E : UPoly ((n:ℚ)+delta s/(p:ℚ)) ((n:ℚ)-delta s/(p:ℚ)) n =
      (if s then padeA p n else padeB p n) := by
    cases s
    · simp [delta,padeB_asPrimeU hp.pos,show (n:ℚ)+(-1)/(p:ℚ)=n-1/(p:ℚ) by ring,show (n:ℚ)-(-1)/(p:ℚ)=n+1/(p:ℚ) by ring]
    · simp [delta,padeA_asPrimeU hp.pos]
  rw [E,←mul_assoc,←map_mul,mul_comm ((S:ℚ)^n)]

/-- Concrete integer normalized prime-exponent Padé congruence, without assuming
    coefficient integrality or normalization. -/
theorem primeConcrete {p n v c : ℕ} (hp : p.Prime) (hpo : Odd p) {a x T : ℤ} (ha : Odd a) (hx : Odd x)
    (hvc : v≤c) (hck : c≤v*(2*n+1))
    (hanchor : a^p ≡ T [ZMOD (2:ℤ)^v])
    (hroot : x^p ≡ T [ZMOD (2:ℤ)^c]) :
    (2:ℤ)^c ∣ a*homogeneous n (primeCoeff p n true) (T-a^p) (a^p) -
      x*homogeneous n (primeCoeff p n false) (T-a^p) (a^p) := by
  have ha0 : a≠0 := by obtain ⟨i,hi⟩ := ha;omega
  have hS : a^p≠0 := pow_ne_zero _ ha0
  have hA := primeHomMap hp n true hS
  have hB := primeHomMap hp n false hS
  simp only [Int.cast_pow,if_true,Bool.false_eq_true,if_false] at hA hB
  have H := normalizedAnchor (primeHomPoly p n true (a^p)) (primeHomPoly p n false (a^p))
    (m:=p) hp.two_le hpo ha hx ((primeD p n:ℚ)*((a:ℚ)^p)^n) hA hB
    hvc hck hanchor hroot
  simpa only [primeHomEval] using H

end
end Erdos850.N41
#print axioms Erdos850.N41.primeHomMap
#print axioms Erdos850.N41.primeConcrete
