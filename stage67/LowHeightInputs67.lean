import LowHeightRemainder66
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
namespace Stage67
open Real Stage66
set_option maxHeartbeats 0

theorem lowInputs67 (p q a b c d t u g D : Nat)
    (hp : p.Prime) (hpmin : 970000000000000<p)
    (hq : q.Prime) (hq11 : 11≤q)
    (hb : 30≤b) (hu : 3≤u) (hg : 5≤g)
    (hd : d=g*D) (hD : u*(b+1)<D)
    (hcd : c.Coprime d) (hod : Odd d) (h3d : ¬3∣d)
    (hheight : 2^a≤p)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u)
    (htern : 3^t<p^1000 ∨ 3^(33*t)<q^u) :
    ∃ w : ℝ, 372≤w ∧ w≤1000 ∧ 31*w≤t ∧ w*log p=(t:ℝ)*log 3 ∧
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
  have hS0 : 93≤S := by
    have H := Nat.mul_le_mul hu (show 31≤b+1 by omega)
    unfold S
    exact_mod_cast H
  have hd5 : 5*(u*(b+1))<d := by
    rw [hd]
    exact (Nat.mul_le_mul_right (u*(b+1)) hg).trans_lt (Nat.mul_lt_mul_of_pos_left hD (by omega : 0<g))
  have hd5R : 5*S<(d:ℝ) := by unfold S; exact_mod_cast hd5
  have hw4 : 4*S<w := by linarith only [hdw,hd5R]
  have hw372 : 372≤w := by linarith only [hw4,hS0]
  have hsmall : 3^t<p^1000 := by
    rcases htern with h|h
    · exact h
    · have hh := largeTernHeight66 p q a b c d t u 1 hp.one_lt hq.pos (by simpa using hheight) h hx hy
      have h1 := Nat.mul_lt_mul_of_pos_left hd5 (by decide : 0<(33:Nat))
      have h2 : 33*(5*(u*(b+1)))<34*(u*(b+1)) := by
        exact h1.trans (by simpa [mul_assoc] using hh)
      omega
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
    linarith only [he,mul_le_mul_of_nonneg_left hlog31 (show 0≤w by linarith only [hw372])]
  have hupper : (c:ℝ)*log 2+(d:ℝ)*log p≤2*(t:ℝ)*log 3 := by
    have h1 := mul_lt_mul_of_pos_right hw4 hpl
    nlinarith only [hYup,huq,he,h1,show 0≤S*log p by positivity]
  exact ⟨w,hw372,hw1000,htw,he,hYlow,hupper⟩

#print axioms Stage67.lowInputs67
end Stage67
