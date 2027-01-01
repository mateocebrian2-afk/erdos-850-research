import InverseGap66
import MediumPlan68
import Ternary75

namespace Stage75
open Real Stage66 Cubic850
set_option maxHeartbeats 0

/-- The ternary logarithmic height w is greater than d−S for S=u(b+e).
The last inequality retains the additive term S to allow adaptive L. -/
theorem capWindow75 (p q a b c d t u e : Nat)
    (hp : p.Prime) (hpmin : 970000000000000<p)
    (hq : q.Prime) (hq11 : 11≤q)
    (hu : 3≤u) (hheight : 2^a≤p^e)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u)
    (hsmall : 3^t<p^1000) :
    ∃ w : ℝ, (d:ℝ)<w+(↑((b+e)*u:ℕ):ℝ) ∧ w≤1000 ∧ 31*w≤t ∧ w*log p=(t:ℝ)*log 3 ∧
      (t:ℝ)*log 3<(c:ℝ)*log 2+(d:ℝ)*log p ∧
      (c:ℝ)*log 2+(d:ℝ)*log p≤(t:ℝ)*log 3+(↑((b+e)*u:ℕ):ℝ)*log p := by
  let w := (t:ℝ)*log 3/log p
  let S := (u:ℝ)*((b+e:ℕ):ℝ)
  have hpR : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp0 : 0<(p:ℝ) := by positivity
  have hpl := log_pos hpR
  have hq0 : 0<(q:ℝ) := by exact_mod_cast hq.pos
  have h3p := log_pos (show (1:ℝ)<3 by norm_num)
  have he : w*log p=(t:ℝ)*log 3 := div_mul_cancel₀ _ hpl.ne'
  have hqX : q≤p^(b+e) := by
    have H := Nat.mul_le_mul_right (p^b) hheight
    rw [←pow_add,Nat.add_comm e b] at H
    exact (show q≤2^a*p^b by omega).trans H
  have hqlog := log_le_log hq0 (show (q:ℝ)≤(p:ℝ)^(b+e) by exact_mod_cast hqX)
  rw [Real.log_pow] at hqlog
  have hYup : (c:ℝ)*log 2+(d:ℝ)*log p<(t:ℝ)*log 3+(u:ℝ)*log q := by
    have H : 2^c*p^d<3^t*q^u := by omega
    rw [←Real.log_pow,←Real.log_pow,←Real.log_pow,←Real.log_pow,
      ←Real.log_mul (by positivity) (by positivity),←Real.log_mul (by positivity) (by positivity)]
    exact log_lt_log (by positivity) (by exact_mod_cast H)
  have hYlow : (t:ℝ)*log 3<(c:ℝ)*log 2+(d:ℝ)*log p := by
    have hqu : 3≤q^u := (show 3≤q by omega).trans
      (by simpa using Nat.pow_le_pow_right hq.pos (by omega : 1≤u))
    have H : 3^t<2^c*p^d := by
      have hh := Nat.mul_le_mul_left (3^t) hqu
      rw [←hy] at hh
      have H : 0<(3:Nat)^t := by positivity
      omega
    rw [←Real.log_pow,←Real.log_pow,←Real.log_pow,←Real.log_mul (by positivity) (by positivity)]
    exact log_lt_log (by positivity) (by exact_mod_cast H)
  have huq : (u:ℝ)*log q≤S*log p := by
    unfold S
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hqlog (by positivity)
  have hdw : (d:ℝ)<w+S := by
    apply (mul_lt_mul_iff_left₀ hpl).mp
    nlinarith only [hYup,huq,he,show 0≤(c:ℝ)*log 2 by positivity]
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
    linarith only [he,mul_le_mul_of_nonneg_left hlog31 (show 0≤w by unfold w; positivity)]
  have hS : (↑((b+e)*u:ℕ):ℝ) = S := by unfold S; rw [Nat.mul_comm, Nat.cast_mul]
  rw [hS]
  exact ⟨w,hdw,hw1000,htw,he,hYlow,by linarith only [hYup,huq]⟩

/-- The original 195 cutoff at L=2. -/
theorem capInputs75 (p q a b c d t u e : Nat)
    (hp : p.Prime) (hpmin : 970000000000000<p)
    (hq : q.Prime) (hq11 : 11≤q)
    (hu : 3≤u) (hgap : max 195 ((b+e)*u)+(b+e)*u≤d) (hheight : 2^a≤p^e)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u)
    (hsmall : 3^t<p^1000) :
    ∃ w : ℝ, 195≤w ∧ w≤1000 ∧ 31*w≤t ∧ w*log p=(t:ℝ)*log 3 ∧
      (t:ℝ)*log 3<(c:ℝ)*log 2+(d:ℝ)*log p ∧
      (c:ℝ)*log 2+(d:ℝ)*log p≤2*(t:ℝ)*log 3 := by
  obtain ⟨w,hdw,hw1000,htw,he,hYlow,hYup⟩ :=
    capWindow75 p q a b c d t u e hp hpmin hq hq11 hu hheight hx hy hsmall
  let S := (↑((b+e)*u:ℕ):ℝ)
  have hgapR : 195+S≤d := by
    unfold S
    exact_mod_cast (show 195+(b+e)*u≤d by omega)
  have hgapS : 2*S≤d := by
    unfold S
    exact_mod_cast (show 2*((b+e)*u)≤d by omega)
  have hw195 : 195≤w := by linarith only [hgapR,hdw]
  have hwS : S≤w := by linarith only [hgapS,hdw]
  have hpl := log_pos (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
  have hupper : (c:ℝ)*log 2+(d:ℝ)*log p≤2*(t:ℝ)*log 3 := by
    have h1 := mul_le_mul_of_nonneg_right hwS hpl.le
    nlinarith only [hYup,he,h1]
  exact ⟨w,hw195,hw1000,htw,he,hYlow,hupper⟩

/-- For every possible binary height bound, d has a uniform upper cap.
Neither c<a nor a separate ternary alternative is needed here. -/
theorem capGeneral75 {p q a b c d t u r e : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hheight : 2^a≤p^e) :
    d < max 195 ((b+e)*u) + (b+e)*u := by
  by_contra! hgap
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨hr1,_,hcd,_,hd6,_,_,_⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho ht hx hy
  rw [hr1,pow_one] at hx
  have hod : Odd d := Nat.odd_iff.mpr (by omega)
  have h3d : ¬3∣d := by omega
  rcases ternary75 p q c d t u hp hpmin h11 hu hcd hod h3d hy with hsmall | hlarge
  · obtain ⟨w,hw,hw',htw,he,hYlow,hupper⟩ :=
      capInputs75 p q a b c d t u e hp hpmin hq h11 hu hgap hheight hx hy hsmall
    obtain ⟨B,hB,hodd,hCong⟩ := signedLow67 hy hod hp h5
    exact closeLow67 hB hodd h3d hod hcd hCong (by linarith only [hw]) h5
      (by omega)
      (by norm_num : (1:ℝ)≤2) he hYlow hupper (extendedFeasible68 t w hw hw' htw)
  · have H := largeTernHeight66 p q a b c d t u e hp.one_lt hq.pos hheight hlarge hx hy
    rw [Nat.mul_assoc,Nat.mul_comm u (b+e)] at H
    omega

theorem cap75 {p q a b c d t u r e : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (_hca : c<a) (hheight : 2^a≤p^e) :
    d < max 195 ((b+e)*u) + (b+e)*u :=
  capGeneral75 h hpmin hheight

end Stage75
#print axioms Stage75.capInputs75
#print axioms Stage75.capGeneral75
#print axioms Stage75.cap75
