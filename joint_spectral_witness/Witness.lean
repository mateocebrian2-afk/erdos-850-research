import Mathlib.Tactic

namespace JointSpectralWitness850

theorem norm_minus (N M : ℤ) :
    (N*M-1)^2-(N-M)^2=(N^2-1)*(M^2-1) := by ring

theorem norm_plus (N M : ℤ) :
    (N*M+1)^2-(N+M)^2=(N^2-1)*(M^2-1) := by ring

theorem center_square_cross (N M : ℤ) :
    N^2*(M^2-1)-M^2*(N^2-1)=-(N-M)*(N+M) := by ring

theorem endpoint_square_cross (N M : ℤ) :
    (N+1)^2*(M-1)^2-(N-1)^2*(M+1)^2=-4*(N-M)*(N*M-1) := by ring

-- The five-type rational moment identity, independent of numerical optimizer.
theorem moment_identities {r a b tau : ℚ}
    (h j m : ℚ) (hh : h=(1-r-a)/999) (hj : j=(tau-r-b)/999)
    (hm : m=r-a-b-h-j) :
    m+a+b+h+j=r ∧
    m+2*a+b+1000*h+j=1 ∧
    m+a+2*b+h+1000*j=tau := by
  constructor
  · linarith
  constructor <;> linarith

theorem affine_interpolation {a b t : ℝ} (ha : 0≤a) (hb : 0≤b)
    (ht : 0≤t) (ht1 : t≤1) : 0≤(1-t)*a+t*b := by positivity

theorem square_convexity {a b t : ℝ} (ht : 0≤t) (ht1 : t≤1) :
    ((1-t)*a+t*b)^2≤(1-t)*a^2+t*b^2 := by
  have hp : 0≤t*(1-t)*(a-b)^2 := by positivity
  calc
    ((1-t)*a+t*b)^2 = (1-t)*a^2+t*b^2-t*(1-t)*(a-b)^2 := by ring
    _ ≤ _ := by linarith

-- Simple exact common-divisor identities used in the ordinary local assignments.
theorem common_gap_sum {p N M : ℤ} (hD : p ∣ N-M) (hS : p ∣ N+M) :
    p ∣ 2*M := by
  have h := dvd_sub hS hD
  convert h using 1 <;> ring

theorem common_gap_product {p N M : ℤ} (hD : p ∣ N-M) (hQ : p ∣ N*M-1) :
    p ∣ M^2-1 := by
  have h := dvd_sub hQ (dvd_mul_of_dvd_left hD M)
  convert h using 1 <;> ring

theorem common_sum_product {p N M : ℤ} (hS : p ∣ N+M) (hQ : p ∣ N*M+1) :
    p ∣ M^2-1 := by
  have h := dvd_sub (dvd_mul_of_dvd_left hS M) hQ
  convert h using 1 <;> ring

#print axioms norm_minus
#print axioms norm_plus
#print axioms center_square_cross
#print axioms endpoint_square_cross
#print axioms moment_identities
#print axioms affine_interpolation
#print axioms square_convexity
#print axioms common_gap_sum
#print axioms common_gap_product
#print axioms common_sum_product
end JointSpectralWitness850
