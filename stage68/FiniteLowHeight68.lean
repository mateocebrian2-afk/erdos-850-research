import LowArithmetic68
import MediumPlan68
namespace Stage68
open Real Stage66 Cubic850
set_option maxHeartbeats 0

/-- For the remaining small b charts, the same determinant gives
    d<195+u(b+1) if the small ternary alternative holds. -/
theorem smallBInputs68 (p q a b c d t u : Nat)
    (hp : p.Prime) (hpmin : 970000000000000<p)
    (hq : q.Prime) (hq11 : 11≤q)
    (hb : b≤12) (hu : 3≤u) (hu15 : u≤15)
    (hgap : 195+u*(b+1)≤d) (hheight : 2^a≤p)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u)
    (hsmall : 3^t<p^1000) :
    ∃ w : ℝ, 195≤w ∧ w≤1000 ∧ 31*w≤t ∧ w*log p=(t:ℝ)*log 3 ∧
      (t:ℝ)*log 3<(c:ℝ)*log 2+(d:ℝ)*log p ∧
      (c:ℝ)*log 2+(d:ℝ)*log p≤2*(t:ℝ)*log 3 := by
  let w := (t:ℝ)*log 3/log p
  let S := (u:ℝ)*((b:ℝ)+1)
  have hpR : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp0 : 0<(p:ℝ) := by positivity
  have hpl := log_pos hpR
  have hq0 : 0<(q:ℝ) := by exact_mod_cast hq.pos
  have h3p := log_pos (show (1:ℝ)<3 by norm_num)
  have he : w*log p=(t:ℝ)*log 3 := div_mul_cancel₀ _ hpl.ne'
  have hqX : q≤p^(b+1) := by
    have H := Nat.mul_le_mul_right (p^b) hheight
    rw [←pow_succ'] at H
    exact (show q≤2^a*p^b by omega).trans H
  have hqlog := log_le_log hq0 (show (q:ℝ)≤(p:ℝ)^(b+1) by exact_mod_cast hqX)
  rw [Real.log_pow] at hqlog
  push_cast at hqlog
  have hYup : (c:ℝ)*log 2+(d:ℝ)*log p<(t:ℝ)*log 3+(u:ℝ)*log q := by
    have H : 2^c*p^d<3^t*q^u := by omega
    rw [←Real.log_pow,←Real.log_pow,←Real.log_pow,←Real.log_pow,
      ←Real.log_mul (by positivity) (by positivity),←Real.log_mul (by positivity) (by positivity)]
    exact log_lt_log (by positivity) (by exact_mod_cast H)
  have hYlow : (t:ℝ)*log 3<(c:ℝ)*log 2+(d:ℝ)*log p := by
    have hqu : 3≤q^u := (show 3≤q by omega).trans (by simpa using Nat.pow_le_pow_right hq.pos (by omega : 1≤u))
    have H : 3^t<2^c*p^d := by
      have hh := Nat.mul_le_mul_left (3^t) hqu
      rw [←hy] at hh
      have H : 0<(3:Nat)^t := by positivity
      omega
    rw [←Real.log_pow,←Real.log_pow,←Real.log_pow,←Real.log_mul (by positivity) (by positivity)]
    exact log_lt_log (by positivity) (by exact_mod_cast H)
  have huq : (u:ℝ)*log q≤S*log p := by
    unfold S
    nlinarith only [mul_le_mul_of_nonneg_left hqlog (show (0:ℝ)≤u by positivity)]
  have hdw : (d:ℝ)<w+S := by
    apply (mul_lt_mul_right hpl).mp
    nlinarith only [hYup,huq,he,show 0≤(c:ℝ)*log 2 by positivity]
  have hgapR : 195+S≤d := by unfold S; exact_mod_cast hgap
  have hw195 : 195≤w := by linarith only [hgapR,hdw]
  have hS : S≤195 := by
    unfold S
    have H := Nat.mul_le_mul hu15 (show b+1≤13 by omega)
    exact_mod_cast H
  have hwS : S≤w := hS.trans hw195
  have hw1000 : w≤1000 := by
    have H := log_lt_log (show (0:ℝ)<3^t by positivity)
      (show (3:ℝ)^t<(p:ℝ)^1000 by exact_mod_cast hsmall)
    rw [Real.log_pow,Real.log_pow] at H
    push_cast at H
    unfold w
    exact (div_le_iff₀ hpl).mpr H.le
  have hpow : (3:ℝ)^31≤p := by
    exact_mod_cast (show (3:Nat)^31≤p by
      exact (by decide : (3:Nat)^31≤970000000000000).trans hpmin.le)
  have hlog31 := log_le_log (by positivity : 0<(3:ℝ)^31) hpow
  rw [Real.log_pow] at hlog31
  push_cast at hlog31
  have htw : 31*w≤t := by
    apply le_of_mul_le_mul_right _ h3p
    linarith only [he,mul_le_mul_of_nonneg_left hlog31 (show 0≤w by linarith only [hw195])]
  have hupper : (c:ℝ)*log 2+(d:ℝ)*log p≤2*(t:ℝ)*log 3 := by
    have h1 := mul_le_mul_of_nonneg_right hwS hpl.le
    nlinarith only [hYup,huq,he,h1]
  exact ⟨w,hw195,hw1000,htw,he,hYlow,hupper⟩


/-- Uniform reduction of the entire inverse low-height region to a
    finite pair of b charts. No gcd, degree-cap or q-tail premise. -/
theorem finiteLowHeight68 (p q a b c d t u : Nat)
    (hp : p.Prime) (hpmin : 970000000000000<p)
    (hq : q.Prime) (hq11 : 11≤q)
    (hb : 6∣b) (hb0 : 0<b) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hca : c<a) (htu : 2*u<t) (hbd : (u+2)*b<d)
    (hcd : c.Coprime d) (hod : Odd d) (h3d : ¬3∣d)
    (hheight : 2^a≤p)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u)
    (htern : 3^t<p^1000 ∨ 3^(33*t)<q^u) :
    (b=6∨b=12) ∧ b*b+b*u≤d ∧ d<195+u*(b+1) := by
  have hbe : Even b := by
    obtain ⟨k,hk⟩ := hb
    exact ⟨3*k,by omega⟩
  have hb12 : b≤12 := by
    by_contra! H
    have H18 : 18≤b := by obtain ⟨k,hk⟩ := hb; omega
    exact closeLargeB68 p q a b c d t u hp hpmin hq hq11 H18 hbe hu hca htu hbd hcd hod h3d hheight hx hy htern
  have hb6 : 6≤b := Nat.le_of_dvd hb0 hb
  have hbb : b=6∨b=12 := by obtain ⟨k,hk⟩ := hb; omega
  have hbu : b*u≤d := by
    have H := Nat.mul_le_mul_right b (show u≤u+2 by omega)
    nlinarith only [H,hbd]
  have hgap : b*b+b*u≤d := by
    by_contra! H
    have Hsmall : d<1000+u*(b+1) := by
      have H1 := Nat.mul_le_mul hb12 hb12
      have H2 := Nat.mul_le_mul hb12 hu.2.1
      omega
    obtain ⟨k,hk,hke,hk40,hkb,hkd,hkg⟩ := chooseDepth68 b d u hb6 hbe hu.1 hu.2.1 hbd Hsmall H
    exact pTailExcl68 p q a b c d t u k hpmin hheight hca (by omega) hu hk hke hk40 hkb hkd hbu hkg hx hy
  have hsmall : 3^t<p^1000 := by
    rcases htern with h|h
    · exact h
    · have H := largeTernHeight66 p q a b c d t u 1 hp.one_lt hq.pos (by simpa using hheight) h hx hy
      have H1 : 34*u*(b+1)≤33*(b*b+b*u) := by
        rcases hbb with rfl|rfl <;> norm_num at * <;> omega
      exact False.elim ((not_lt_of_ge (H1.trans (Nat.mul_le_mul_left 33 hgap))) H)
  have hcap : d<195+u*(b+1) := by
    by_contra! H
    obtain ⟨w,hw,hw',htw,he,hYlow,hupper⟩ := smallBInputs68 p q a b c d t u hp hpmin hq hq11 hb12 hu.1 hu.2.1 H hheight hx hy hsmall
    obtain ⟨B,hB,ho,hCong⟩ := signedLow67 hy hod hp (by omega)
    exact closeLow67 hB ho h3d hod hcd hCong (by linarith only [hw]) (by omega)
      (by exact_mod_cast (show (0:ℝ)<t by linarith only [hw,htw]))
      (by norm_num : (1:ℝ)≤2) he hYlow hupper (extendedFeasible68 t w hw hw' htw)
  exact ⟨hbb,hgap,hcap⟩
#print axioms Stage68.finiteLowHeight68
end Stage68
