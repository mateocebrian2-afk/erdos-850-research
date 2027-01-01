import Energy76
import Newton76
import Techo76
import Firma21

namespace Stage76
open Cubic850 Cubic850.N21 Real Finset

/-- Strengthened ternary obstruction, including both the row cost and
the valuation cutoff at c on the error columns. -/
theorem close76 {B : ℤ} {q t u c : ℕ} {w L : ℝ} (hb : B=(q:ℤ) ∨ B = -(q:ℤ))
    (ho : ¬ (3:ℤ) ∣ B) (h3 : ¬ 3 ∣ u) (hu : Odd u) (htu : Nat.Coprime t u)
    (h : B^u * (-2:ℤ)^t ≡ 1 [ZMOD (3:ℤ)^c])
    (hw : 0 < w) (hq : 5 ≤ q) (hc : 0 < c) (hL : 1 ≤ L)
    (he : w * log q = c*log 3)
    (hz : (c:ℝ)*log 3 < t*log 2 + u*log q)
    (hz' : (t:ℝ)*log 2 + u*log q ≤ L*c*log 3) (hp : feasible76 c w L) : False := by
  obtain ⟨W,H,K,r,R,D,k,F,P⟩ := hp
  obtain ⟨hK,hJ,hn,hs,hh⟩ := techo76 P hw hq hc hL he hz hz'
  let e : Fin (W*K) ≃ Fin W × Fin K := finProdFinEquiv.symm
  obtain ⟨l,m,Z,A,hZ,hA,hM,htop⟩ :=
    firma21 (by omega : 0 < q) hb ho htu hn P.hh P.hw hK hJ e F P.hf hs
  obtain ⟨G,f,hi,hd⟩ := weights76 (@col76) ho h3 hu h e l m
  rw [hM] at hd
  have he' := N20.logBound Nat.prime_three hZ hA hd
  rw [← Finset.mul_sum,Nat.cast_mul,N20.rows e] at he'
  simp only [Nat.cast_ofNat] at he'
  have hl := log_pos (by norm_num : (1:ℝ) < 3)
  have ht := (htop.trans hh).trans_lt (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right P.hgap (show 0 < (K:ℝ)^2 by positivity)) hl)
  have hlow : W*K ≤ c := by
    exact_mod_cast (mul_le_mul_of_nonneg_right P.hr (Nat.cast_nonneg K : (0:ℝ) ≤ K)).trans P.hlo
  have hwgt := energy76 (r:=r) hlow P.hk P.hK hi
  linarith only [ht,he',mul_le_mul_of_nonneg_right hwgt hl.le]

end Stage76
#print axioms Stage76.close76
