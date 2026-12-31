import TernaryCore62
import Superelliptic62

namespace Stage62
open Cubic850 Real
set_option exponentiation.threshold 1100
set_option maxHeartbeats 0

/-- Transfer the exact original determinant to both orientations. No
    inequality between a and c or between b and d occurs here. -/
theorem ternaryDichotomy62 {p q c d t u : Nat}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5≤p) (hp40 : 40000≤p)
    (hq11 : 11≤q) (hu : 3≤u) (hod : Odd d) (hcd : c.Coprime d)
    (h3 : ¬3∣d) (hy : 2^c*p^d+1=3^t*q^u) :
    3^t<p^1000 ∨ 3^(33*t)<q^u := by
  by_contra! h
  obtain ⟨hlow,hu'⟩ := h
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 := zero_lt_one.trans hp1
  have h3' := log_pos (show (1:ℝ)<3 by norm_num)
  let w := (t:ℝ)*log 3/log p
  have he : w*log p = (t:ℝ)*log 3 := div_mul_cancel₀ _ (log_pos hp1).ne'
  have hw : 1000 ≤ w := by
    have hh := log_le_log (by positivity : 0 < (p:ℝ)^1000)
      (by exact_mod_cast hlow : (p:ℝ)^1000 ≤ 3^t)
    rw [log_pow,log_pow] at hh
    apply (le_div_iff₀ (log_pos hp1)).mpr
    simpa only [Nat.cast_ofNat] using hh
  have hl : (t:ℝ)*log 3 < c*log 2 + d*log p := by
    have hqu : 3 ≤ q^u := (show 3 ≤ q by omega).trans
      (by simpa using Nat.pow_le_pow_right hq.pos (by omega : 1 ≤ u))
    have h : 3^t < 2^c*p^d := by
      have hh := Nat.mul_le_mul_left (3^t) hqu
      rw [←hy] at hh
      have : 0 < (3:ℕ)^t := by positivity
      omega
    rw [←log_pow,←log_pow,←log_pow,←log_mul (by positivity) (by positivity)]
    exact Real.log_lt_log (by positivity) (by exact_mod_cast h)
  have h9 : 9*w ≤ t := by
    have h' : (3:ℝ)^9 ≤ p := by exact_mod_cast (show 3^9 ≤ p by omega)
    have h'' := log_le_log (by norm_num : (0:ℝ) < 3^9) h'
    rw [log_pow] at h''
    push_cast at h''
    apply le_of_mul_le_mul_right _ h3'
    linarith only [he,mul_le_mul_of_nonneg_left h'' (show 0 ≤ w by linarith only [hw])]
  have ht : 1000 ≤ t := by exact_mod_cast (show (1000:ℝ) ≤ t by linarith only [h9,hw])
  have hz' : 2^c*p^d ≤ 3^(34*t) := by
    have hh := Nat.mul_le_mul_left (3^t) hu'
    rw [←hy,←pow_add,show t+33*t=34*t by omega] at hh
    omega
  obtain ⟨B,hb,ho,h'⟩ := signed21 hy hod hp h5
  apply close21 hb ho h3 hod hcd h' hw h5 ht (by norm_num : (1:ℝ) ≤ 34) he hl _
    (pequenoAbierto21 hw h9)
  rw [←log_pow,←log_pow,←log_mul (by positivity) (by positivity),
    show (34:ℝ)*t = ↑(34*t:ℕ) by push_cast; rfl,←log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hz')

/-- All arithmetic hypotheses of the new inverse estimate follow from the
    original family and the previously established structural bounds.
    No determinant or finite certificate is assumed here. -/
theorem inverseFamilyCap62 {p q a b c d t u r : Nat}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 100000000<p) (ht : t<2*p)
    (hca : c<a) (hbd : (u+2)*b<d) (hm : MatveevQThree62) :
    let ell := (a:ℝ)*log 2/log p+b
    ell<cap62 u ∧ (b:ℝ)≤ell ∧
    (u≤15 → ell<420000000000) ∧
    (d:ℝ)<2*(u:ℝ)*(cap62 u+1000) ∧
    (b<500 ∨ 66*(b:ℝ)<(u:ℝ)*ell) := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,htu,hx,hy⟩ := h
  obtain ⟨hr1,hod,_,_,_,_,_,_,_,_,_,_,_,hhalf⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc h6 hb (by omega) hr (by omega) hu ho hx hy
  obtain ⟨_,_,hcd,_,hd6,_,_,_,_,_,_,_,_⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho htu hx hy
  have hbd' : b≤d := by
    have H := Nat.le_mul_of_pos_left b (show 0<u+2 by omega)
    omega
  have Hhalf : p^(2*b)≤3^(t-u) := by
    rw [min_eq_left hbd',show t-u+(u-t)=t-u by omega] at hhalf
    rw [Nat.mul_comm 2 b,pow_mul]
    exact (Nat.pow_le_pow_left hhalf.le 2).trans (by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega))
  rw [hr1,pow_one] at hx
  exact inverseCap62 p q a b c d t u hp hpmin (by omega) hca hbd hu htu ht hx hy
    Hhalf (ternaryDichotomy62 hp hq h5 (by omega) h11 hu hod hcd (by omega) hy) hm

/-- Fixed u effective search, from the original Family850 and
    inherited strip/orientation estimates. The only external inputs are
    the classical Matveev and Berczes-Evertse-Gyory bounds. -/
theorem inverseFamilyFixedU62 {p q a b c d t u r : Nat}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 100000000<p) (ht : t<2*p)
    (hca : c<a) (hbd : (u+2)*b<d) (hm : MatveevQThree62) (hBEG : BEGBound62) :
    p<box62 u ∧ q<box62 u ∧ a<box62 u ∧ b<box62 u ∧
      c<box62 u ∧ d<box62 u ∧ t<box62 u := by
  have H := inverseFamilyCap62 h hpmin ht hca hbd hm
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,htu,hx,hy⟩ := h
  have hD := integerDegreeCap62 d u hu H.2.2.2.1
  have H0 : b≤d := by
    have H := Nat.le_mul_of_pos_left b (show 0<u+2 by omega)
    omega
  obtain ⟨hpB,hqB⟩ := primeCaps62 (degreeCap62 u) p q c d t u hp.pos hq.pos (by omega) hD hu hy hBEG
  have hr1 := (positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho htu hx hy).1
  rw [hr1,pow_one] at hx
  have ha3q : a≤3*q := (leTwoPow62 a).trans ((Nat.le_mul_of_pos_right (2^a) (pow_pos hp.pos b)).trans (by omega))
  unfold box62
  omega

#print axioms Stage62.ternaryDichotomy62
#print axioms Stage62.inverseFamilyCap62
#print axioms Stage62.inverseFamilyFixedU62
end Stage62
