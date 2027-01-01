import Main81
import Short81
import Triple81

import Caps82
import General82
import Signed82

namespace Stage82
open Stage81 Cubic850 Stage77 Stage78 Stage79 Stage80 Real
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 1200

/-- Three-column interpolation applies also at the least signed period. -/
theorem gridBound82 {p q a b c d t r : ℕ}
    (h : (p,q,a,b,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hm : scope80 p)
    (hb : b=6) {k j : ℕ} (hk : 0<k) (hg : t-3=2*j*k)
    (hdiv : p^b ∣ 9^j-1) (hhalf : p^b<3^j) (hc : Nat.Coprime k 3)
    (hval : 2*(b:ℝ)*k*log p < t*log 3) : k≤29 := by
  by_contra! hlarge
  have hk30 : k≠30 := by rintro rfl; exact (by decide : ¬ Nat.Coprime 30 3) hc
  have hbig : 186 ≤ b*k := by rw [hb]; omega
  obtain ⟨w,_,_,he,_⟩ := window77 h hpmin hca
  have hpL := primeLog79 hpmin
  have hp0 : 0<log p := by linarith only [hpL]
  have hw : 2*(b:ℝ)*k<w := by
    apply lt_of_mul_lt_mul_right _ hp0.le
    linarith only [he,hval]
  have hbk : (186:ℝ)≤(b:ℝ)*k := by exact_mod_cast hbig
  have hw0 : 0<w := by linarith only [hw,hbk]
  obtain ⟨ha,h1000,h100⟩ := caps82 h hpmin hca he hm
  have hdl : 69696 < d := by
    by_contra! hsmall
    linarith only [(short81 h hpmin hca he hm).2.1 hsmall,hw,hbk]
  have hdu : d ≤ 1200000000000 := by
    have H := (starting80 h hpmin hca hm).2.2.2.2 (by decide)
    omega
  obtain ⟨s,x,z,_,hs,hs3,hsc,hx,hz,hx1,hz1,heq,hX,hZ⟩ := fold82 h hpmin hca hk j hg hdiv hhalf hc
  obtain ⟨hp,_,_,_,_,_,h6,hpos,_⟩ := h
  have hb6 := Nat.le_of_dvd hpos h6
  have he' : x^3*z^s ≡ 1 [ZMOD (p:ℤ)^d] := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,heq,add_sub_cancel_left]
    exact dvd_mul_left _ _
  obtain ⟨R,hR,hxR,hzR⟩ := bezout81 3 s x z _ _ (by decide) hs hsc hx1 hz1 he'
  have htier {v : ℕ} (ht : (v:ℝ)*w≤t) : (v:ℝ) * log 3 ≤ log p := by
    apply le_of_mul_le_mul_left _ hw0
    linarith only [he,mul_le_mul_of_nonneg_right ht (log_pos (by norm_num : (1:ℝ)<3)).le]
  have hlog3 : 1 < log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith only [exp_one_lt_d9]
  have hpB : 1 ≤ (p:ℤ)^b := one_le_pow₀ (by omega)
  have hx0 : x≠0 := by intro h; rw [h,abs_zero] at hx; omega
  have b6 : (6:ℝ)≤b := by exact_mod_cast hb6
  have gap (W : ℝ) (hw' : w≤W*(2*(b:ℝ)*k)) :
      log |(z:ℝ)| ≤ W*b*log p := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<2*k by positivity)
    linarith only [mul_le_mul_of_nonneg_right hw' hp0.le,hZ,he]
  have block := fun (A C : ℕ) (W H : ℝ) =>
    triple81 p b d s A C x z R W H hp hb6 (by omega) hdu hpL (by omega)
      hR hxR hzR hx0 (hpB.trans_lt hz) (by simpa using hX)
  have hP : (6:ℝ)*34.5 ≤ (b:ℝ)*log p := mul_le_mul b6 hpL (by norm_num) (by positivity)
  rcases lt_or_ge (t:ℝ) (100*w) with hl|hl
  · apply block 5300 1400 1.706 0.907 (gap _ (by linarith only [hbk,h100 hl]))
    all_goals norm_num
    linarith only [hP]
  rcases lt_or_ge (t:ℝ) (1000*w) with ht|ht
  · have hp100 : 100≤log p := by
      have hh := htier (v:=100) (by simpa using hl)
      norm_num at hh
      linarith only [hh,hlog3]
    apply block 5100 1600 1.88 0.968 (gap _ (by linarith only [hbk,h1000 ht]))
    all_goals norm_num
    linarith only [mul_le_mul b6 hp100 (by norm_num) (by positivity)]
  have hh := htier (v:=1000) (by simpa using ht)
  have hp1000 : 1000≤log p := by norm_num at hh; linarith only [hh,hlog3]
  apply block 5026 1650 1.982 0.9965 (gap _ (by linarith only [hbk,ha]))
  all_goals norm_num
  linarith only [mul_le_mul b6 hp1000 (by norm_num) (by positivity)]

/-- Both the original multiplier k and its extra factor j are bounded together. -/
theorem sharp82 {p q a c d t r : ℕ}
    (h : (p,q,a,6,c,d,t,3,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hm : scope80 p) :
    ∃ k j : ℕ, 0<k ∧ 0<j ∧ t-3=Nat.gcd (t-3) (p-1)*k ∧
      Nat.gcd (t-3) (p-1)=2*halfOrder82 p*j ∧
      Nat.Coprime (k*j) 3 ∧ k*j≤29 := by
  obtain ⟨k,j,hk,hj,hg,hh,hc,hval,hdiv,hhalf⟩ := signed82 h hpmin hca
  refine ⟨k,j,hk,hj,hg,hh,hc,?_⟩
  have he : t-3=2*halfOrder82 p*(k*j) := by rw [hg,hh]; ring
  exact gridBound82 h hpmin hca hm rfl (Nat.mul_pos hk hj) he hdiv hhalf hc
    (by norm_num; push_cast at hval; linarith only [hval])

theorem count82 : choices81 29 = [1,2,4,5,7,8,10,11,13,14,16,17,19,20,22,23,25,26,28,29] :=
  by decide +kernel

end Stage82
#print axioms Stage82.gridBound82
#print axioms Stage82.sharp82
#print axioms Stage82.count82
