import Mathlib.Tactic
namespace CRTSmallRoot850

def F (z : ℤ) : ℤ := z*(z*z-1)
def mix (z D l : ℤ) : ℤ := F z+l*(F (z+D)-F z)

theorem shift_diff (z D : ℤ) :
    F (z+D)-F z=D*(3*z^2+3*z*D+D^2-1) := by unfold F; ring

theorem mix_left {q z D l : ℤ} (hl : q∣l) (hf : q∣F z) :
    q∣mix z D l := by
  unfold mix
  exact dvd_add hf (dvd_mul_of_dvd_left hl _)

theorem mix_right {q z D l : ℤ} (hl : q∣l-1) (hf : q∣F (z+D)) :
    q∣mix z D l := by
  have he : mix z D l=F (z+D)+(l-1)*(F (z+D)-F z) := by unfold mix; ring
  rw [he]
  exact dvd_add hf (dvd_mul_of_dvd_left hl _)

theorem unassigned_product {q0 q1 z D : ℤ} (h0 : q0∣F z)
    (h1 : q1∣F (z+D)) : q0*q1∣F z*F (z+D) := by
  exact mul_dvd_mul h0 h1

-- The odd-part gcd argument in the note supplies the first hypothesis.
theorem modulus_floor {M N Q : ℝ} (hM : 2≤M) (hN : M+1≤N)
    (h : (N^2-1)*M*(M-1)<2*Q) : M^4<4*Q := by
  have hp : 0≤M*(M-1) := mul_nonneg (by linarith) (by linarith)
  have hn : M^2≤N^2-1 := by
    have hs : 0≤(N-M-1)*(N+M+1) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hm : M^2/2≤M*(M-1) := by
    have hx : 0≤M*(M-2) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right hn hp
  have h2 := mul_le_mul_of_nonneg_left hm (show 0≤M^2 by positivity)
  nlinarith [h1,h2,h]

-- Fixed 15-dimensional LLL norm test: X^4<=4Q and Q>1920²*4^7.
theorem fixed_dimension_cut {X Q : ℝ}
    (hX : 0≤X) (hQ : 0<Q) (hxq : X^4≤4*Q)
    (hbig : (1920:ℝ)^2*4^7<Q) :
    1920*X^14<Q^4 := by
  have hp : (X^4)^7≤(4*Q)^7 := by gcongr
  have hh : (1920*X^14)^2<(Q^4)^2 := calc
    _ = (1920:ℝ)^2*(X^4)^7 := by ring
    _ ≤ (1920:ℝ)^2*(4*Q)^7 := by gcongr
    _ = ((1920:ℝ)^2*4^7)*Q^7 := by ring
    _ < Q*Q^7 := mul_lt_mul_of_pos_right hbig (by positivity)
    _ = _ := by ring
  by_contra! hnot
  have hc : (Q^4)^2≤(1920*X^14)^2 := by gcongr
  linarith

theorem threshold_value : (1920:ℕ)^2*4^7=60397977600 := by norm_num

theorem certified_zero {z q : ℤ} (hq : 0<q) (hd : q∣z) (ha : |z|<q) :
    z=0 := by
  rcases hd with ⟨k,hk⟩
  by_contra hn
  have hk0 : k≠0 := by intro h0; subst k; simp at hk; exact hn hk
  have hkpos : 0 < |k| := abs_pos.mpr hk0
  have hk1 : 1 ≤ |k| := by omega
  have hprod := mul_le_mul_of_nonneg_left hk1 hq.le
  rw [hk,abs_mul,abs_of_pos hq] at ha
  omega

#print axioms shift_diff
#print axioms mix_left
#print axioms mix_right
#print axioms unassigned_product
#print axioms modulus_floor
#print axioms fixed_dimension_cut
#print axioms threshold_value
#print axioms certified_zero
end CRTSmallRoot850
