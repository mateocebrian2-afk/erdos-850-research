import Main79

namespace Stage90
open Real
set_option maxHeartbeats 2400000

/-- Scalar form of the signed rectangular test. G allows a gain of log G
    in the cost for every exponent omitted from the interpolating set. -/
theorem smBudget90 {A B C E F M G D U b N m K P Y : ℝ}
    (ha : 0 < A) (ha' : A < 1) (hb : B ≤ b) (hb0 : 0 < B) (hm : 1 ≤ M)
    (hd : M*b*U ≤ D) (hc : 0.694 ≤ C*P) (he : log D ≤ E*P+log G)
    (hf : Y ≤ 2*F*U*P) (hg : 1 ≤ G)
    (hK : G*(1+2*A/M)*(1+1/M) ≤ B*A)
    (hcost : ((1+2*A/M)*C + (1-A+2*A/M)*E + F)*(1+1/M) < B*A*(1-A))
    (hP : 0<P) (hU : 0<U) (hM : M ≤ m) (hN : N ≤ A*U) (hN' : A*U ≤ N+1)
    (hwidth : N+1 ≤ U) (hleft : (N+1)*m*b ≤ D+(N+1)*b)
    (hdegree : K = U*m+2*N) (hk : 1 ≤ K) :
    K*log 2 + (K-(N+1)*m)*log K + N*(D*P/U) + m*(Y/2) < D*P := by
  have hb' : 0<b := hb0.trans_le hb
  have hm' : 0<M := by linarith only [hm]
  have hm0 : 0<m := hm'.trans_le hM
  have hD : 0<D := lt_of_lt_of_le (by positivity) hd
  have hG : 0<G := by linarith only [hg]
  have hk0 : 0<K := by linarith only [hk]
  have hR : B*A*(U*m) ≤ (1+1/M)*D := by
    have hh : U*b ≤ D/M := (le_div_iff₀ hm').mpr (by linarith only [hd])
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    linarith only [hleft,hh,mul_le_mul_of_nonneg_right hwidth hb'.le,
      mul_le_mul_of_nonneg_right hN' (show 0≤m*b by positivity),
      mul_le_mul_of_nonneg_right hb (show 0≤A*U*m by positivity)]
  have hK' : K ≤ (1+2*A/M)*(U*m) := by
    have heq : 2*A/M*M=2*A := div_mul_cancel₀ _ hm'.ne'
    linarith only [hdegree,hN,congrArg (fun z : ℝ => z*U) heq,
      mul_le_mul_of_nonneg_left hM (show 0≤2*A/M*U by positivity)]
  have hN0 : K-(N+1)*m ≤ (1-A+2*A/M)*(U*m) := by
    linarith only [hK',mul_le_mul_of_nonneg_right hN' hm0.le]
  have hKD : G*K ≤ D := by
    apply le_of_mul_le_mul_left _ (show 0<B*A by positivity)
    linarith only [mul_le_mul_of_nonneg_left hK' (show 0≤B*A*G by positivity),
      mul_le_mul_of_nonneg_left hR (show 0≤G*(1+2*A/M) by positivity),
      mul_le_mul_of_nonneg_right hK hD.le]
  have hlogK : log K ≤ E*P := by
    have h := (log_le_log (show 0<G*K by positivity) hKD).trans he
    rw [Real.log_mul hG.ne' hk0.ne'] at h
    linarith only [h]
  let L := (1+2*A/M)*C + (1-A+2*A/M)*E + F
  have hmain : L*(U*m) < (1-A)*D := by
    by_cases hL : 0 ≤ L
    · apply lt_of_mul_lt_mul_left _ (show 0<B*A by positivity).le
      change L*(1+1/M) < B*A*(1-A) at hcost
      linarith only [mul_le_mul_of_nonneg_left hR hL,mul_lt_mul_of_pos_right hcost hD]
    · have h1 : 0<1-A := by linarith only [ha']
      exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
        (le_of_not_ge hL) (by positivity)) (by positivity)
  have h2 : K*log 2 ≤ (1+2*A/M)*(U*m)*(C*P) :=
    (mul_le_mul_of_nonneg_right hK' (log_nonneg (by norm_num))).trans
      (mul_le_mul_of_nonneg_left (show log 2 ≤ C*P by linarith only [hc,log_two_lt_d9])
        (by positivity))
  have h3 : (K-(N+1)*m)*log K ≤ (1-A+2*A/M)*(U*m)*(E*P) := by
    have h1 : 0<1-A := by linarith only [ha']
    exact (mul_le_mul_of_nonneg_right hN0 (log_nonneg hk)).trans
      (mul_le_mul_of_nonneg_left hlogK (by positivity))
  have hX : N*(D*P/U) ≤ A*(D*P) := by
    rw [←mul_div_assoc]
    exact (div_le_iff₀ hU).mpr (by
      linarith only [mul_le_mul_of_nonneg_right hN (show 0≤D*P by positivity)])
  unfold L at hmain
  linarith only [h2,h3,hX,mul_le_mul_of_nonneg_left hf hm0.le,mul_lt_mul_of_pos_right hmain hP]

end Stage90
#print axioms Stage90.smBudget90
