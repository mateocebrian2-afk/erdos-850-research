import Depth81
import Fold81
import Lower81

namespace Stage81
open Cubic850 Stage77 Stage78 Stage79 Stage80 Real
set_option maxHeartbeats 2400000

private theorem slopeCost81 (b k m d P X Z w : ℝ)
    (hb : 6≤b) (hk : 0<k) (hm : 1000≤m) (hd : 2*m*b<d+b)
    (hp : 34.5≤P) (hX : 3*X ≤ d*P) (hZ : 2*k*Z ≤ w*P)
    (hcost : d*P ≤ 5*m+X+m*Z) :
    2.665*b*k*P < w*P+10*k := by
  have hp0 : 0<P := by linarith
  have hb0 : 0<b := by linarith
  have hm0 : 0<m := by linarith
  have h1 : 1.3325*b*P < 5+Z := by
    apply lt_of_mul_lt_mul_left _ hm0.le
    linarith only [mul_lt_mul_of_pos_right hd hp0,hX,hcost,
      mul_le_mul_of_nonneg_right hm (mul_pos hb0 hp0).le,mul_pos hb0 hp0]
  linarith only [mul_lt_mul_of_pos_left h1 hk,hZ]

/-- At every prime above the family cutoff, and with no Matveev input,
    the price of k in the cubic shift increases from 2 to at least 2.616
    as soon as w reaches 450. -/
theorem slope81 {p q a b c d t r k : ℕ} {w : ℝ}
    (h : (p,q,a,b,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (he : w*log p=(t:ℝ)*log 3) (hw : 450≤w)
    (hk : 0<k) (hg : t-3=Nat.gcd (t-3) (p-1)*k) (hc : Nat.Coprime k 3) :
    2.665*(b:ℝ)*k*log p < w*log p+10*k ∧
    2.616*(b:ℝ)*k < w ∧ (1000*w≤(t:ℝ) → 2.663*(b:ℝ)*k < w) := by
  have hd := depth81 h hpmin hca he hw
  have hdp := degree79 h hpmin hca
  obtain ⟨s,x,z,_,hs,hs3,hsc,hx,hz,hx1,hz1,heq,hX,hZ⟩ :=
    fold81 h hpmin hca hk hg hc
  obtain ⟨hp,_,_,_,_,_,h6,hb,_⟩ := h
  have hb6 := Nat.le_of_dvd hb h6
  obtain ⟨m,hm,hdm,hmd,hkm⟩ := choose81 b d hb6 hd
  have cost := lower81 p b c d s m x z hp (by omega) hb6 hs hs3 hsc hm hdm
    (by omega) hdp hx hz hx1 hz1 heq
  have hr := primeLog79 hpmin
  have hp0 : 0<log p := by linarith only [hr]
  have hb' : (6:ℝ)≤b := by exact_mod_cast hb6
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have H := slopeCost81 b k m d (log p) (log (|x|:ℝ)) (log (|z|:ℝ)) w hb' hk'
    (by exact_mod_cast hm) (by exact_mod_cast hmd) hr (by simpa using hX) (he.symm ▸ hZ) cost
  have prod : 6*34.5 ≤ (b:ℝ)*log p := mul_le_mul hb' hr (by norm_num) (by positivity)
  refine ⟨H,?_,?_⟩
  · apply lt_of_mul_lt_mul_right _ hp0.le
    linarith only [H,mul_le_mul_of_nonneg_right prod hk'.le,hk']
  · intro ht
    have hpL : 1000 ≤ log p := by
      have hl : 1 < log 3 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        linarith only [exp_one_lt_d9]
      apply le_of_mul_le_mul_left _ (show 0<w by linarith)
      linarith only [he,ht,mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg (α:=ℝ) t)]
    have prod' : 6*1000 ≤ (b:ℝ)*log p := mul_le_mul hb' hpL (by norm_num) (by positivity)
    apply lt_of_mul_lt_mul_right _ hp0.le
    linarith only [H,mul_le_mul_of_nonneg_right prod' hk'.le,hk']

end Stage81
#print axioms Stage81.slope81
