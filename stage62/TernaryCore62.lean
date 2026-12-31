import Det21
import Techo21
import Firma21
import Parametros21

namespace Cubic850
open N21 Real Finset

private theorem energy21 {G N c : ℕ} (hn : N ≤ c)
    {f : Fin N → Idx G N} (hi : Function.Injective f) :
    (N:ℝ)*((N:ℝ)-1)/2 ≤ ((∑ j, wt c (f j):ℕ):ℝ) := by
  let h := (N:ℝ)-1/2
  have hh : h ≤ (c:ℝ) := by unfold h;linarith [show (N:ℝ) ≤ c by exact_mod_cast hn]
  apply le_trans _ (N20.dual hi (wt c) h)
  simp only [Fintype.sum_sum_type,wt,max_eq_right (sub_nonpos.mpr hh),sum_const_zero,add_zero]
  have h1 := N20.cap G N 1 (by norm_num)
  rw [Fin.sum_univ_eq_sum_range (fun i => max (h-(i:ℝ)) 0)]
  simp only [one_mul,←sub_sub,sub_right_comm (N:ℝ) _ (1/2)] at h1
  unfold h
  linarith only [h1]

theorem close21 {B : ℤ} {q t u c : ℕ} {w L : ℝ} (hb : B=(q:ℤ) ∨ B = -(q:ℤ))
    (ho : ¬ (3:ℤ) ∣ B) (h3 : ¬ 3 ∣ u) (hu : Odd u) (htu : Nat.Coprime t u)
    (h : B^u * (-2:ℤ)^t ≡ 1 [ZMOD (3:ℤ)^c])
    (hw : 1000 ≤ w) (hq : 5 ≤ q) (hc : 1000 ≤ c) (hL : 1 ≤ L)
    (he : w * log q = c*log 3)
    (hz : (c:ℝ)*log 3 < t*log 2 + u*log q)
    (hz' : (t:ℝ)*log 2 + u*log q ≤ L*c*log 3) (hp : feasible21 c w L) : False := by
  obtain ⟨W,H,K,r,R,D,k,F,P⟩ := hp
  obtain ⟨hK,hJ,hn,hs,hh⟩ := techo21 P hw hq hc hL he hz hz'
  let e : Fin (W*K) ≃ Fin W × Fin K := finProdFinEquiv.symm
  obtain ⟨l,m,Z,A,hZ,hA,hM,htop⟩ :=
    firma21 (by omega : 0 < q) hb ho htu hn P.hh P.hw hK hJ e F P.hf hs
  obtain ⟨G,f,hi,hd⟩ := weights ho h3 hu h e l m
  rw [hM] at hd
  have he' := N20.logBound Nat.prime_three hZ hA hd
  rw [N20.rows e] at he'
  simp only [Nat.cast_ofNat] at he'
  have hl := log_pos (by norm_num : (1:ℝ) < 3)
  have ht := (htop.trans hh).trans_lt (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right P.hgap (show 0 < (K:ℝ)^2 by positivity)) hl)
  have hlow : W*K ≤ c := by
    exact_mod_cast (mul_le_mul_of_nonneg_right P.hr (Nat.cast_nonneg K : (0:ℝ) ≤ K)).trans P.hlo
  have hwgt := energy21 hlow hi
  rw [Nat.cast_mul] at hwgt
  unfold lower21 at ht
  linarith only [ht,he',mul_le_mul_of_nonneg_right hwgt hl.le]

theorem signed21 {p q c d t u : ℕ} (hy : 2^c*p^d+1 = 3^t*q^u)
    (hd : Odd d) (hp : Nat.Prime p) (h5 : 5 ≤ p) :
    ∃ B : ℤ, (B = (p:ℤ) ∨ B = -(p:ℤ)) ∧ (¬ (3:ℤ) ∣ B) ∧
    B^d * (-2:ℤ)^c ≡ 1 [ZMOD (3:ℤ)^t] := by
  have hh : -((2:ℤ)^c*p^d) ≡ 1 [ZMOD (3:ℤ)^t] := by
    have hh' : (2:ℤ)^c*p^d+1 = 3^t*q^u := by exact_mod_cast hy
    apply Int.modEq_iff_dvd.mpr
    exact ⟨(q:ℤ)^u,by rw [←hh'];ring⟩
  have hp' : ¬ (3:ℤ) ∣ (p:ℤ) := by
    intro h
    have h' : (3:ℕ) ∣ p := by exact_mod_cast h
    rcases (Nat.dvd_prime hp).mp h' with hh|hh <;> omega
  rcases Nat.even_or_odd c with he|ho
  · exact ⟨-p,Or.inr rfl,by simpa only [dvd_neg] using hp',
      by rw [he.neg_pow,hd.neg_pow,neg_mul,mul_comm];exact hh⟩
  · exact ⟨p,Or.inl rfl,hp',by rw [ho.neg_pow,mul_neg,mul_comm];exact hh⟩

end Cubic850
#print axioms Cubic850.close21
#print axioms Cubic850.signed21
