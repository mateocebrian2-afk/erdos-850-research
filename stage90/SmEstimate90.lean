import SmRoot90
import SmSlots90

namespace Stage90
open Cubic850 Stage81 Real Finset
set_option maxHeartbeats 2400000

/-- Height budget for a width n+1 and m translation levels.
    Since u is odd, the first indices 2i are distinct modulo u.
    The upper exponent K = u m + 2 n accounts for the signed square root. -/
theorem smEstimate90 {p q a b c d t u r : ℕ}
    (H : (p,q,a,b,c,d,t,u,r) ∈ Family850) (hca : c < a)
    {n m : ℕ} (hn : n < u) (hm : 0 < m) (hdm : d ≤ (n+1)*m*b) :
    let K := u*m + 2*n
    (d:ℝ)*log p ≤ K*log 2 + ((K:ℝ)-(n+1:ℝ)*m)*log K +
      (n:ℝ)*(d*log p/u) + (m:ℝ)*(((t:ℝ)-u)*log 3/2) := by
  intro K
  obtain ⟨x,z,hx,hz,hx1,hz1,heq,hX,hZ⟩ := smRoot90 H hca
  obtain ⟨hp,_,_,_,_,_,_,hb,hd,_,hu,ho,_⟩ := H
  have hsc := Nat.coprime_two_left.mpr ho
  obtain ⟨R,hR,hxR,hzR⟩ := bezout81 u 2 x z _ _ (by omega) (by decide) hsc hx1 hz1 heq
  obtain ⟨E,S,f,hS,hf,hsub,hE,htrans,hmod,hshape⟩ :=
    smSlots90 (m:=m) hn hsc hxR hzR
  have hz' : z≠1 := by intro hh; rw [hh,Int.cast_one,abs_one] at hz;exact (lt_irrefl _ hz)
  obtain ⟨T,hT,hcount,hne⟩ := subset81 K u E S z f hz' hf hsub hE htrans
  have hTK : T ⊆ range (K+1) := hT.trans hE
  have hN : d≤(T.card-1)*b := hdm.trans (Nat.mul_le_mul_right _ (by omega))
  have hsize (a : ℕ) (ha : a ∈ T) :
      |(f a:ℝ)| ≤ Real.exp ((n:ℝ)*(d*log p/u) + (m:ℝ)*(((t:ℝ)-u)*log 3/2)) := by
    obtain ⟨i,j,hi,hj,he⟩ := hshape a (hT ha)
    have hx' : 0 < |(x:ℝ)| := by linarith only [hx]
    have hz'' : 0 < |(z:ℝ)| := by linarith only [hz]
    rw [he]
    push_cast
    rw [abs_mul,abs_pow,abs_pow,←Real.log_le_iff_le_exp (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    refine add_le_add ?_ ?_
    · have hU : 0 < (u:ℝ) := by exact_mod_cast (show 0<u by omega)
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (log_nonneg hx)).trans
        (mul_le_mul_of_nonneg_left ((le_div_iff₀ hU).mpr (by linarith only [hX])) (by positivity))
    · rw [←hZ,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (log_nonneg hz.le)
  have hu0 : 0 < u := by omega
  have hK : 0<K := by unfold K; positivity
  have lower := estimate81 p b d K (u*m) R T f _ hp hb hK hTK hN hR
    (fun i hi => hmod i (hT hi)) hne hsize
  have hT' : ((n:ℝ)+1)*m+1 ≤ T.card := by
    exact_mod_cast (show (n+1)*m+1 ≤ T.card by omega)
  have hk := Real.log_nonneg (show (1:ℝ) ≤ K by exact_mod_cast hK)
  linarith only [lower,mul_le_mul_of_nonneg_right hT' hk]

end Stage90
#print axioms Stage90.smEstimate90
