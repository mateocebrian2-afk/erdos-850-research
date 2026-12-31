import LowPlan67
import LowHeightInputs67
namespace Stage67
open Real Cubic850 Stage66
set_option maxHeartbeats 0

theorem excludeLow67 (p q a b c d t u g D : Nat)
    (hp : p.Prime) (hpmin : 970000000000000<p)
    (hq : q.Prime) (hq11 : 11≤q)
    (hb : 30≤b) (hu : 3≤u) (hg : 5≤g)
    (hd : d=g*D) (hD : u*(b+1)<D)
    (hcd : c.Coprime d) (hod : Odd d) (h3d : ¬3∣d)
    (hheight : 2^a≤p)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u)
    (htern : 3^t<p^1000 ∨ 3^(33*t)<q^u) : False := by
  obtain ⟨w,hw372,hw1000,htw,he,hYlow,hupper⟩ := lowInputs67 p q a b c d t u g D
    hp hpmin hq hq11 hb hu hg hd hD hcd hod h3d hheight hx hy htern
  obtain ⟨B,hB,ho,hCong⟩ := signedLow67 hy hod hp (by omega)
  exact closeLow67 hB ho h3d hod hcd hCong (by linarith only [hw372]) (by omega)
    (by exact_mod_cast (show (0:ℝ)<t by linarith only [htw,hw372]))
    (by norm_num : (1:ℝ)≤2) he hYlow hupper (lowFeasible67 t w hw372 hw1000 htw)

/-- This excludes the entire specific low-height, small-u, g>1 region
    of stage 66 using the generalized original determinant, independently
    of the ancillary p-tail reduction. The range is conditional on
    the inherited published p bound, degree cap and structural facts. -/
theorem closeFive67 (p q a b c d t u g B D J : Nat)
    (hp : p.Prime) (hpmin : 970000000000000<p)
    (hq : q.Prime) (hq11 : 11≤q)
    (hb : 6∣b) (hb0 : 0<b) (hg : 5≤g) (hg6 : g.Coprime 6)
    (hB : 0<B) (hBe : 2∣B) (hBq : B<q)
    (hbrel : b=g*B) (hdrel : d=g*D) (hc : 3≤c)
    (hu3 : 3≤u) (hu15 : u≤15) (huo : Odd u) (htu : 2*u<t)
    (hD : Odd D) (hbd : (u+2)*b<d)
    (hcd : c.Coprime d) (hod : Odd d) (h3d : ¬3∣d)
    (hpq : p^b<q) (hheight : 2^a≤p)
    (hdcap : d≤2*u*(700000001000+26200000000*u))
    (hJ : J+c*B=a*D)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u)
    (htern : 3^t<p^1000 ∨ 3^(33*t)<q^u) : False := by
  have Hbg : g*6∣b := hg6.mul_dvd_of_dvd_of_dvd ⟨B,hbrel⟩ hb
  have hb30 : 30≤b := (Nat.mul_le_mul_right 6 hg).trans (Nat.le_of_dvd hb0 Hbg)
  have hgpos : 0<g := by omega
  have hDle : D≤d := by rw [hdrel]; exact Nat.le_mul_of_pos_left _ hgpos
  have hDp := digitThreshold66 p d D u hpmin hu15 hDle hdcap
  have hrel : d*B=b*D := by rw [hbrel,hdrel]; ring
  have Hbd : (u+2)*B<D := by
    rw [hbrel,hdrel] at hbd
    have H : g*((u+2)*B)<g*D := by simpa [mul_assoc,mul_left_comm,mul_comm] using hbd
    exact Nat.lt_of_mul_lt_mul_left H
  have huD : u≤D := by
    have H := Nat.le_mul_of_pos_right (u+2) hB
    omega
  have hL := actualLower66 p q a b c d t u B D J u (by omega) hq hq11 hB hBe hBq hc
    (by omega) (by omega) le_rfl (by omega) hD hDp huo (by omega) (by omega) hpq hJ hrel hx hy
  have hD' := heightRestriction66 p q a b c B D J u 1 (by omega) hq.pos (by omega) huD (by positivity)
    (by simpa using hheight) hJ hx hL
  have hD0 : u*(b+1)<D := by
    simp only [one_mul] at hD'
    rw [mul_add,mul_one,mul_comm u b]
    omega
  exact excludeLow67 p q a b c d t u g D hp hpmin hq hq11 hb30 hu3 hg hdrel hD0 hcd hod h3d hheight hx hy htern

#print axioms Stage67.excludeLow67
#print axioms Stage67.closeFive67
end Stage67
