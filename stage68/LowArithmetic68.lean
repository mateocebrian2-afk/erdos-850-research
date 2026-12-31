import PTail68
import LowPlan68
namespace Stage68
open Real Stage66 Cubic850
set_option maxHeartbeats 0

/-- The large ternary alternative is impossible in this low-height region,
    independently of the gcd of b and d. -/
theorem smallAlternative68 (p q a b c d t u : Nat)
    (hp : 1<p) (hq : 0<q) (hb : 12≤b) (hu : u≤15)
    (hbd : (u+2)*b<d) (hheight : 2^a≤p)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u)
    (htern : 3^t<p^1000 ∨ 3^(33*t)<q^u) : 3^t<p^1000 := by
  rcases htern with h|h
  · exact h
  · have H := largeTernHeight66 p q a b c d t u 1 hp hq (by simpa using hheight) h hx hy
    have H1 := Nat.mul_lt_mul_of_pos_left hbd (by decide : 0<(33:Nat))
    have H2 : 34*u*(b+1)≤33*((u+2)*b) := by
      nlinarith only [Nat.mul_le_mul_right b hu, hb, hu]
    exact False.elim ((not_lt_of_ge H2) (H1.trans H))

/-- Select the even truncation depth at or below b and d/b.
    The small ternary alternative yields depth <=40 for b>=42. -/
theorem chooseDepth68 (b d u : Nat) (hb : 6≤b) (hbe : Even b)
    (hu3 : 3≤u) (hu15 : u≤15)
    (hbd : (u+2)*b<d) (hsmall : d<1000+u*(b+1))
    (hgap : d<b*b+b*u) :
    ∃ k : Nat, 0<k ∧ Even k ∧ k≤40 ∧ k≤b ∧ k*b≤d ∧ d-b*u<k*b := by
  let m := d/(2*b)
  let j := 2*m
  let k := min b j
  have hbpos : 0<b := by omega
  have hM : (2*b)*m≤d := by unfold m; exact Nat.mul_div_le d (2*b)
  have hR : d<(2*b)*(m+1) := by
    have H := Nat.mod_add_div d (2*b)
    have H' := Nat.mod_lt d (by omega : 0<2*b)
    change d%(2*b)+(2*b)*m=d at H
    nlinarith only [H,H']
  have hjD : j*b≤d := by unfold j; nlinarith only [hM]
  have hjgap : d<j*b+2*b := by unfold j; nlinarith only [hR]
  have hjpos : 0<j := by
    by_contra! h
    have H : j=0 := by omega
    rw [H] at hjgap
    rw [zero_mul,zero_add] at hjgap
    have H2 := Nat.mul_le_mul_right b (show 2≤u+2 by omega)
    omega
  have kpos : 0<k := lt_min hbpos hjpos
  have kbe : Even k := by
    unfold k
    rcases le_total b j with H|H
    · simpa [min_eq_left H] using hbe
    · rw [min_eq_right H]
      exact ⟨m,by unfold j; omega⟩
  have hkb : k≤b := min_le_left _ _
  have hkj : k≤j := min_le_right _ _
  have hkD : k*b≤d := (Nat.mul_le_mul_right b hkj).trans hjD
  have hk40 : k≤40 := by
    by_cases H : b≤40
    · exact hkb.trans H
    · have hbn : 42≤b := by rcases hbe with ⟨r,hr⟩; omega
      have H1 : d<40*b := by
        have HH := Nat.mul_le_mul_right (b+1) hu15
        omega
      have H2 := Nat.mul_le_mul_right b hkj
      by_contra! HH
      have H3 := Nat.mul_le_mul_right b (show 40≤k by omega)
      omega
  have hbdu : b*u≤d := by
    have H := Nat.mul_le_mul_right b (show u≤u+2 by omega)
    nlinarith only [H,hbd]
  have hkd : d-b*u<k*b := by
    have H : d-b*u+b*u=d := Nat.sub_add_cancel hbdu
    rcases le_total b j with Hbj|Hbj
    · have Hk : k=b := min_eq_left Hbj
      rw [Hk]
      omega
    · have Hk : k=j := min_eq_right Hbj
      rw [Hk]
      have HH := Nat.mul_le_mul_right b (show 2≤u by omega)
      nlinarith only [H,hjgap,HH]
  exact ⟨k,kpos,kbe,hk40,hkb,hkD,hkd⟩

/-- If the p-tail has not excluded the tuple, the ternary exponent
    already has enough logarithmic height for the low determinant. -/
theorem largeGapInputs68 (p q a b c d t u : Nat)
    (hp : p.Prime) (hpmin : 970000000000000<p)
    (hq : q.Prime) (hq11 : 11≤q)
    (hb : 18≤b) (hu : 3≤u) (hu15 : u≤15)
    (hgap : b*b+b*u≤d) (hheight : 2^a≤p)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u)
    (hsmall : 3^t<p^1000) :
    ∃ w : ℝ, 309≤w ∧ w≤1000 ∧ 31*w≤t ∧ w*log p=(t:ℝ)*log 3 ∧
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
  have hgapR : (b:ℝ)*b+(b:ℝ)*u≤d := by exact_mod_cast hgap
  have hbR : (18:ℝ)≤b := by exact_mod_cast hb
  have huR : (u:ℝ)≤15 := by exact_mod_cast hu15
  have hwLower : (b:ℝ)*b-u<w := by unfold S at hdw; nlinarith only [hgapR,hdw]
  have hw309 : 309≤w := by nlinarith only [hwLower,hbR,huR,sq_nonneg ((b:ℝ)-18)]
  have hwS : S<w := by
    unfold S
    nlinarith only [hwLower,hbR,huR,sq_nonneg ((b:ℝ)-18),
      mul_nonneg (sub_nonneg.mpr hbR) (sub_nonneg.mpr huR)]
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
    linarith only [he,mul_le_mul_of_nonneg_left hlog31 (show 0≤w by linarith only [hw309])]
  have hupper : (c:ℝ)*log 2+(d:ℝ)*log p≤2*(t:ℝ)*log 3 := by
    have h1 := mul_lt_mul_of_pos_right hwS hpl
    nlinarith only [hYup,huq,he,h1]
  exact ⟨w,hw309,hw1000,htw,he,hYlow,hupper⟩

theorem closeLargeB68 (p q a b c d t u : Nat)
    (hp : p.Prime) (hpmin : 970000000000000<p)
    (hq : q.Prime) (hq11 : 11≤q)
    (hb : 18≤b) (hbe : Even b) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hca : c<a) (htu : 2*u<t) (hbd : (u+2)*b<d)
    (hcd : c.Coprime d) (hod : Odd d) (h3d : ¬3∣d)
    (hheight : 2^a≤p)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u)
    (htern : 3^t<p^1000 ∨ 3^(33*t)<q^u) : False := by
  have hsmall := smallAlternative68 p q a b c d t u hp.one_lt hq.pos (by omega) hu.2.1 hbd hheight hx hy htern
  have hdsmall := smallTernHeight66 p q a b c d t u 1 hp.one_lt (by simpa using hheight) hsmall hx hy
  by_cases hgap : d<b*b+b*u
  · obtain ⟨k,hk,hke,hk40,hkb,hkd,hkg⟩ := chooseDepth68 b d u (by omega) hbe hu.1 hu.2.1 hbd hdsmall hgap
    have hbu : b*u≤d := by
      have H := Nat.mul_le_mul_right b (show u≤u+2 by omega)
      nlinarith only [H,hbd]
    exact pTailExcl68 p q a b c d t u k hpmin hheight hca (by omega) hu hk hke hk40 hkb hkd hbu hkg hx hy
  · obtain ⟨w,hw,hw',htw,he,hYlow,hupper⟩ := largeGapInputs68 p q a b c d t u hp hpmin hq hq11 hb hu.1 hu.2.1 (by omega) hheight hx hy hsmall
    obtain ⟨B,hB,ho,hCong⟩ := signedLow67 hy hod hp (by omega)
    exact closeLow67 hB ho h3d hod hcd hCong (by linarith only [hw]) (by omega)
      (by exact_mod_cast (show (0:ℝ)<t by linarith only [hw,htw]))
      (by norm_num : (1:ℝ)≤2) he hYlow hupper (lowFeasible68 t w hw hw' htw)

#print axioms Stage68.smallAlternative68
#print axioms Stage68.chooseDepth68
#print axioms Stage68.largeGapInputs68
#print axioms Stage68.closeLargeB68
end Stage68
