import FiniteLowHeight68
namespace Stage69
open Real Stage68 Cubic850
set_option maxHeartbeats 0

/-- Sharp chart-dependent bounds on the ternary logarithmic height.
    The lower bound b^2 comes independently from the negative p-tail. -/
theorem chartInputs69 (p q a b c d t u : Nat)
    (hp : p.Prime) (hpmin : 970000000000000<p)
    (hq : q.Prime) (hq11 : 11≤q)
    (hb : b=6∨b=12) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hca : c<a) (htu : 2*u<t)
    (hgap : b*b+b*u≤d) (hheight : 2^a≤p)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    ∃ w : ℝ, (b:ℝ)^2≤w ∧ (d:ℝ)-(u:ℝ)*((b:ℝ)+1)≤w ∧
      w≤(d:ℝ)-(b:ℝ)*u+1 ∧ 31*w≤t ∧ w*log p=(t:ℝ)*log 3 ∧
      (t:ℝ)*log 3<(c:ℝ)*log 2+(d:ℝ)*log p ∧
      (∀ L : ℝ, 1≤L → (u:ℝ)*((b:ℝ)+1)≤(L-1)*w →
        (c:ℝ)*log 2+(d:ℝ)*log p≤L*(t:ℝ)*log 3) := by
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
    have hqu : 3≤q^u := (show 3≤q by omega).trans (by simpa using Nat.pow_le_pow_right hq.pos (show 1≤u by have := hu.1; omega))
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

  have hbpos : 0<b := by omega
  have hbe : Even b := by rcases hb with rfl|rfl <;> decide
  have hbu : b*u≤d := by omega
  have hb2 : b*b≤d := by omega
  have htail := pTailLower68 p q a b c d t u b hpmin hheight (by omega) hu hbpos hbe (by omega) le_rfl hb2 hx hy
  rw [←pow_mul] at htail
  have htEq : 3^t=3^(t-u)*3^u := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
  have h2u : 2≤(3:Nat)^u := by
    have H := Nat.pow_le_pow_right (by decide : 0<(3:Nat)) (show 1≤u by have := hu.1; omega)
    omega
  have htLower : p^(b*b)<3^t := by
    rw [htEq]
    exact htail.trans_le (by simpa [mul_comm] using Nat.mul_le_mul_left (3^(t-u)) h2u)
  have htLowerR := log_lt_log (show (0:ℝ)<(p:ℝ)^(b*b) by positivity)
    (show (p:ℝ)^(b*b)<(3:ℝ)^t by exact_mod_cast htLower)
  rw [Real.log_pow,Real.log_pow] at htLowerR
  push_cast at htLowerR
  have hwb2 : (b:ℝ)^2≤w := by
    apply (mul_le_mul_right hpl).mp
    nlinarith only [htLowerR,he]
  have hpow : (3:ℝ)^31≤p := by
    exact_mod_cast (show (3:Nat)^31≤p by
      exact (by decide : (3:Nat)^31≤970000000000000).trans hpmin.le)
  have hlog31 := log_le_log (by positivity : 0<(3:ℝ)^31) hpow
  rw [Real.log_pow] at hlog31
  push_cast at hlog31
  have htw : 31*w≤t := by
    apply le_of_mul_le_mul_right _ h3p
    linarith only [he,mul_le_mul_of_nonneg_left hlog31 (show 0≤w by linarith only [hwb2,sq_nonneg (b:ℝ)])]
  have hT := shiftUpper68 p q a b c d t u hp.pos hca (by have := hu.1; omega) (by omega) hbu hx hy
  have hTR := log_lt_log (show (0:ℝ)<(3:ℝ)^(t-u) by positivity)
    (show (3:ℝ)^(t-u)<(p:ℝ)^(d-b*u) by exact_mod_cast hT)
  rw [Real.log_pow,Real.log_pow] at hTR
  rw [Nat.cast_sub (by omega : u≤t),Nat.cast_sub hbu] at hTR
  push_cast at hTR
  have huR : (u:ℝ)≤31 := by exact_mod_cast (show u≤31 by have := hu.2.1; omega)
  have hulg : (u:ℝ)*log 3≤log p := (mul_le_mul_of_nonneg_right huR h3p.le).trans hlog31
  have hwhi : w≤(d:ℝ)-(b:ℝ)*u+1 := by
    apply (mul_le_mul_right hpl).mp
    nlinarith only [hTR,hulg,he]
  refine ⟨w,hwb2,?_,hwhi,htw,he,hYlow,?_⟩
  · unfold S at hdw; linarith only [hdw]
  · intro L hL hLS
    have H := mul_le_mul_of_nonneg_right hLS hpl.le
    unfold S at huq
    nlinarith only [H,hYup,huq,he,congrArg (fun z : ℝ => L*z) he]
#print axioms Stage69.chartInputs69
end Stage69
