import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ExternalFivePacking

theorem small_divisor_zero {r z : ℤ} (hr : 0<r) (hd : r∣z)
    (hlt : |z|<r) : z=0 := by
  obtain ⟨a,rfl⟩ := hd
  by_cases ha : a=0
  · simp [ha]
  · have ha1 : 1≤|a| := by
      by_cases hp : 0≤a
      · rw [abs_of_nonneg hp]; omega
      · rw [abs_of_neg (by omega : a<0)]; omega
    rw [abs_mul,abs_of_pos hr] at hlt
    have hm := mul_le_mul_of_nonneg_left ha1 hr.le
    linarith

theorem small_signed_injective {r x y : ℤ}
    (hx : 0<x ∧ 2*x<r) (hy : 0<y ∧ 2*y<r)
    (h : r∣x-y ∨ r∣x+y) : x=y := by
  have hr : 0<r := by omega
  rcases h with h | h
  · have hlt : |x-y|<r := abs_lt.mpr ⟨by omega,by omega⟩
    have hz := small_divisor_zero hr h hlt
    omega
  · have hlt : |x+y|<r := abs_lt.mpr ⟨by omega,by omega⟩
    have hz := small_divisor_zero hr h hlt
    omega

theorem monomial_prime_unique {s t i j k l : ℕ}
    (hs : s.Prime) (ht : t.Prime) (hst : s≠t)
    (h : s^i*t^j=s^k*t^l) : i=k ∧ j=l := by
  have hfac := congrArg Nat.factorization h
  rw [Nat.factorization_mul (pow_ne_zero _ hs.ne_zero) (pow_ne_zero _ ht.ne_zero),
      Nat.factorization_mul (pow_ne_zero _ hs.ne_zero) (pow_ne_zero _ ht.ne_zero),
      hs.factorization_pow,ht.factorization_pow,hs.factorization_pow,ht.factorization_pow] at hfac
  constructor
  · have hv := congrArg (fun z : ℕ →₀ ℕ => z s) hfac
    simpa [Finsupp.single_apply,hst,Ne.symm hst] using hv
  · have hv := congrArg (fun z : ℕ →₀ ℕ => z t) hfac
    simpa [Finsupp.single_apply,hst,Ne.symm hst] using hv

def mono {m n : ℕ} (s t : ℕ) (x : Fin m × Fin n) : ℕ :=
  s^x.1.val*t^x.2.val

-- Abstract sign classes: supplied by the center subgroup in the application.
-- This proves its full rectangle injection from the exact integer monomials.
theorem rectangle_inject {G : Type*} [Fintype G]
    {s t r m n : ℕ} (hs : s.Prime) (ht : t.Prime) (hst : s≠t)
    (f : Fin m × Fin n → G)
    (hsize : ∀ (x : Fin m × Fin n), 0<(mono s t x : ℤ) ∧ 2*(mono s t x : ℤ)<r)
    (hmod : ∀ x y, f x=f y →
      ((r:ℤ)∣(mono s t x : ℤ)-(mono s t y : ℤ)) ∨
      ((r:ℤ)∣(mono s t x : ℤ)+(mono s t y : ℤ))) :
    m*n≤Fintype.card G := by
  have hf : Function.Injective f := by
    intro x y heq
    have hz := small_signed_injective (hsize x) (hsize y) (hmod x y heq)
    have hnat : mono s t x=mono s t y := by exact_mod_cast hz
    obtain ⟨h1,h2⟩ := monomial_prime_unique hs ht hst (by simpa [mono] using hnat)
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  simpa using Fintype.card_le_of_injective f hf

theorem floor_budget {R S : ℝ} (hS : 0<S) :
    R<3*S*((⌊R/(3*S)⌋₊ : ℝ)+1) := by
  have hpos : 0<3*S := by positivity
  have hp := (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one (R/(3*S)))
  linarith [show (((⌊R/(3*S)⌋₊ : ℝ)+1)*(3*S)) =
    3*S*((⌊R/(3*S)⌋₊ : ℝ)+1) by ring]

-- The weight bound uses the whole subgroup, not just the Q rectangle.
theorem packing_weight {R S T A B N : ℝ}
    (hR : 0<R) (hS : 0<S) (hT : 0<T) (hA : 0<A) (hB : 0<B)
    (hx : R<3*S*A) (hy : R<3*T*B) (hc : A*B≤N) :
    R^2<9*N*S*T := by
  have h1 := mul_lt_mul_of_pos_right hx hR
  have h2 := mul_lt_mul_of_pos_left hy (show 0<3*S*A by positivity)
  have h3 := mul_le_mul_of_nonneg_left hc (show 0≤9*S*T by positivity)
  nlinarith

-- Raising the larger center modulus from t to t^m adds only t-powers
-- to the order, coprime to the smaller center order.
theorem larger_lift_gcd {a b t d : ℕ} (hc : Nat.Coprime t a) :
    Nat.gcd a (b*t^d)=Nat.gcd a b :=
  Nat.Coprime.gcd_mul_right_cancel_right b (hc.pow_left d)

theorem weighted_order_product {R S T N os Ot g E M : ℝ}
    (hR : 0<R) (hS : 0<S) (hT : 0<T)
    (hN : 0<N) (hM : 0<M) (hg : 0<g)
    (hpack : R^2<9*N*S*T) (hs : S<os) (ht : M*T<Ot)
    (horder : os*Ot≤g*E) :
    M*R^2<9*g*N*E := by
  have h1 := mul_lt_mul_of_pos_left hpack hM
  have h2 := mul_lt_mul_of_pos_right hs (show 0<M*T by positivity)
  have h3 := mul_lt_mul_of_pos_left ht (show 0<os by linarith)
  have h4 := mul_lt_mul_of_pos_left (lt_trans h2 h3) (show 0<9*N by positivity)
  have h5 := mul_le_mul_of_nonneg_left horder (show 0≤9*N by positivity)
  nlinarith

theorem weighted_compare {R E F h M : ℝ}
    (hR : 0<R) (hF : 0<F) (hM : 0<M)
    (hlo : M*R^2<9*F*E)
    (hup : E<20000000000000*R*h) :
    M*R<180000000000000*F*h := by
  have hm := mul_lt_mul_of_pos_left hup (show 0<9*F by positivity)
  have hp : R*(M*R)<R*(180000000000000*F*h) := by nlinarith
  exact (mul_lt_mul_left hR).mp hp

theorem height_cascade {R H F h : ℝ}
    (hR : 0<R) (hh : 0<h) (hF : 0<F)
    (hup : R<180000000000000*F*h)
    (hH : H<15000000000000*R^2*h) :
    H<5*(10:ℝ)^41*F^2*h^3 := by
  have hsq : R^2<(180000000000000*F*h)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hup) (show 0<180000000000000*F*h+R by positivity)]
  have hm := mul_lt_mul_of_pos_right hsq
    (show 0<15000000000000*h by positivity)
  have hpos : 0<F^2*h^3 := by positivity
  norm_num
  nlinarith

theorem cutoff {H F S y h : ℝ}
    (hF : 0<F) (hS : 1≤S) (hy : 1≤y) (hh : 0<h)
    (heq : H=(10:ℝ)^49*F^2*S^3*y^3)
    (hlog : h<120*S+3*(y-1))
    (hH : H<5*(10:ℝ)^41*F^2*h^3) : False := by
  have hle : h≤120*S*y := by
    nlinarith [mul_nonneg (show 0≤120*S-3 by linarith)
      (show 0≤y-1 by linarith)]
  have hp : h^3≤(120*S*y)^3 := by gcongr
  have hm := mul_le_mul_of_nonneg_left hp
    (show 0≤5*(10:ℝ)^41*F^2 by positivity)
  have hpos : 0<F^2*S^3*y^3 := by positivity
  have hconst : 5*(10:ℝ)^41*120^3<(10:ℝ)^49 := by norm_num
  have hstrict := mul_lt_mul_of_pos_right hconst hpos
  have hk : H<H := calc
    H < 5*(10:ℝ)^41*F^2*h^3 := hH
    _ ≤ 5*(10:ℝ)^41*F^2*(120*S*y)^3 := hm
    _ = (5*(10:ℝ)^41*120^3)*(F^2*S^3*y^3) := by ring
    _ < (10:ℝ)^49*(F^2*S^3*y^3) := hstrict
    _ = H := by rw [heq]; ring
  exact (lt_irrefl H) hk

theorem multiplicity_growth {R v F h M L : ℝ}
    (hh : 0<h) (hM : 0<M)
    (hdiv : L≤v) (hv : v<500000000000*R*h)
    (hR : M*R<180000000000000*F*h) :
    M*L<9*(10:ℝ)^25*F*h^2 := by
  have h1 := mul_le_mul_of_nonneg_left hdiv hM.le
  have h2 := mul_lt_mul_of_pos_left hv hM
  have h3 := mul_lt_mul_of_pos_right hR (show 0<500000000000*h by positivity)
  norm_num
  nlinarith

theorem determinant_quotient {R S T N D H m : ℝ}
    (hR : 0<R) (hS : 0<S) (hT : 0<T)
    (hN : 0<N) (hm : 0<m) (hD : D=N*m)
    (hpack : R^2<9*N*S*T) (hdet : D*S*T<4*H*R) :
    m*R<36*H := by
  have h1 := mul_lt_mul_of_pos_left hpack hm
  have h2 := mul_lt_mul_of_pos_left hdet (show 0<(9:ℝ) by norm_num)
  rw [hD] at h2
  have hp : R*(m*R)<R*(36*H) := by nlinarith
  exact (mul_lt_mul_left hR).mp hp

theorem deficit_split (b j n alpha delta excess : ℕ)
    (hj : j≤alpha) (hb : b=alpha+delta) (hd : delta=n+excess) :
    b-j-n=(alpha-j)+excess := by omega

#print axioms small_divisor_zero
#print axioms small_signed_injective
#print axioms monomial_prime_unique
#print axioms rectangle_inject
#print axioms floor_budget
#print axioms packing_weight
#print axioms larger_lift_gcd
#print axioms weighted_order_product
#print axioms weighted_compare
#print axioms height_cascade
#print axioms cutoff
#print axioms multiplicity_growth
#print axioms determinant_quotient
#print axioms deficit_split
end ExternalFivePacking
