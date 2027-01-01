import Inputs79
import Degree79
import Sign75

namespace Stage80
open Real Cubic850 Stage75 Stage79
set_option maxHeartbeats 2400000

/-- Either choice of sign gives the same square. Choose the one
    with residue 1 modulo p^b. -/
private theorem signedHalf80 (p b c d u X Z : ℕ)
    (hp : p.Prime) (hp5 : 5≤p) (hbd : b≤d)
    (hZp : ¬p∣Z) (hX : (p:ℤ)^b ∣ (X:ℤ)-1)
    (hE : Z^2*X^u=1+2^c*p^d) :
    ∃ z : ℤ, (p:ℤ)^b ∣ z-1 ∧ |z|=(Z:ℤ) ∧ z^2=(Z:ℤ)^2 := by
  have he : (Z:ℤ)^2*(X:ℤ)^u=1+2^c*(p:ℤ)^d := by exact_mod_cast hE
  have hP : (p:ℤ)^b ∣ (X:ℤ)^u*1^2-1^2 := by
    have H := (Int.modEq_iff_dvd.mpr hX).pow u
    rw [one_pow] at H
    rw [one_pow,mul_one]
    exact Int.modEq_iff_dvd.mp H
  obtain ⟨eps,hes,hs⟩ := sign75 p b d c ((p:ℤ)^b) ((X:ℤ)^u) 1 1 Z hp (by omega)
    hbd (by exact_mod_cast hp.not_dvd_one) (by exact_mod_cast hZp) (dvd_refl _) hP he
  rw [one_mul,mul_one] at hs
  rcases hes with rfl|rfl
  · exact ⟨Z,hs,abs_of_nonneg (Int.natCast_nonneg _),rfl⟩
  · refine ⟨-(Z:ℤ),?_,by rw [abs_neg,abs_of_nonneg (Int.natCast_nonneg _)],by ring⟩
    rw [show -(Z:ℤ)-1 = -((Z:ℤ) - -1) by ring]
    exact dvd_neg.mpr hs

/-- For odd u, a principal square root of x modulo p^d is supplied
    directly by x^u z^2 = 1. No choice of a modular inverse is needed. -/
private theorem liftRoot80 (u : ℕ) (x z M N : ℤ) (ho : Odd u)
    (hx : M ∣ x-1) (hz : M ∣ z-1) (he : x^u*z^2 ≡ 1 [ZMOD N]) :
    ∃ R : ℤ, M ∣ R-1 ∧ R^2 ≡ x [ZMOD N] ∧ R^u*z ≡ 1 [ZMOD N] := by
  obtain ⟨v,hv⟩ := ho
  let R := x^(v+1)*z
  have hR : M ∣ R-1 := by
    have H := ((Int.modEq_iff_dvd.mpr hx).pow (v+1)).mul (Int.modEq_iff_dvd.mpr hz)
    simpa [R] using H.dvd
  have hR2 : R^2 ≡ x [ZMOD N] := by
    unfold R
    rw [mul_pow,←pow_mul,show (v+1)*2=u+1 by omega,pow_succ,mul_right_comm]
    simpa using he.mul_right x
  refine ⟨R,hR,hR2,?_⟩
  rw [hv,pow_succ,pow_mul]
  refine (((hR2.pow v).mul_right R).mul_right z).trans ?_
  unfold R
  rw [←mul_assoc,←pow_add,show v+(v+1)=u by omega,mul_assoc,←pow_two]
  exact he

/-- Use the signed half-shift as the second coordinate. The original
    height estimate for x is preserved and the other logarithm is halved. -/
theorem root80 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) :
    ∃ x z R : ℤ, (p:ℤ)^b < x ∧ (p:ℤ)^b < |z| ∧ (p:ℤ)^b ∣ R-1 ∧
      R^2 ≡ x [ZMOD (p:ℤ)^d] ∧ R^u*z ≡ 1 [ZMOD (p:ℤ)^d] ∧
      (u:ℝ)*Real.log (x:ℝ) ≤ d*Real.log p ∧ 2*Real.log (|z|:ℝ) ≤ t*Real.log 3 := by
  obtain ⟨hbd,_,_,hX,he,hlogX,hlogY⟩ := inputs79 h hca (degree79 h hpmin hca)
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  have hbd' : b ≤ d := by rw [add_mul] at hbd; omega
  obtain ⟨hr1,_,hto,_,_,_,_,_,_,_,_,_,_,hhalf⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc h6 hb (by omega) hr (by omega) hu ho hx hy
  rw [min_eq_left hbd',Nat.sub_eq_zero_of_le (by omega : u≤t),Nat.add_zero] at hhalf
  rw [hr1,pow_one] at hx
  have heven : Even (t-u) := by
    rcases hto with ⟨k,hk⟩
    rcases ho with ⟨l,hl⟩
    exact ⟨k-l,by omega⟩
  let X := 2^a*p^b+1
  let Z := 3^((t-u)/2)
  have hZ2 : Z^2=3^(t-u) := by
    unfold Z
    rw [←pow_mul,Nat.div_mul_cancel (even_iff_two_dvd.mp heven)]
  have heq : Z^2*X^u=1+2^c*p^d := by
    unfold X
    rw [hZ2,hx,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel (by omega : u≤t),←hy,add_comm]
  have hZp : ¬p∣Z := fun hh =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<p) (hp.dvd_of_dvd_pow hh)
  obtain ⟨z,hz,habs,hz2⟩ := signedHalf80 p b c d u X Z hp h5 hbd' hZp hX heq
  have he' : (X:ℤ)^u*z^2 ≡ 1 [ZMOD (p:ℤ)^d] := by
    rw [hz2,←Nat.cast_pow Z 2,hZ2]
    exact he
  obtain ⟨R,hR,hR2,hRz⟩ := liftRoot80 u X z _ _ ho hX hz he'
  refine ⟨X,z,R,?_,?_,hR,hR2,hRz,?_,?_⟩
  · have H := Nat.le_mul_of_pos_left (p^b) (show 0<2^a by positivity)
    exact_mod_cast (show p^b<X by unfold X; omega)
  · rw [habs]
    exact_mod_cast hhalf
  · simpa only [Int.cast_natCast] using hlogX
  · rw [←hZ2,Nat.cast_pow,Real.log_pow] at hlogY
    have hzR : |(z:ℝ)|=(Z:ℝ) := by exact_mod_cast habs
    rw [hzR]
    simpa using hlogY

end Stage80

#print axioms Stage80.root80
