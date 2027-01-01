import Energy82
import Newton80
import Techo82
import Firma82

namespace Stage82
open Stage80 Cubic850 Cubic850.N21 Real Finset

/-- Strengthened ternary obstruction, including both the row cost and
the valuation cutoff at 2c on the error columns. -/
theorem close82 {B : ℤ} {q t u c : ℕ} {w L : ℝ} (hb : B=(q:ℤ) ∨ B = -(q:ℤ))
    (ho : ¬ (3:ℤ) ∣ B) (h3 : ¬ 3 ∣ u) (hu : Odd u) (htu : Nat.Coprime t u)
    (h : B^u * (-2:ℤ)^t ≡ 1 [ZMOD (3:ℤ)^c])
    (hw : 0 < w) (hq : 5 ≤ q) (hc : 0 < c) (hL : 1 ≤ L)
    (he : w * log q = c*log 3)
    (hz : (c:ℝ)*log 3 < t*log 2 + u*log q)
    (hz' : (t:ℝ)*log 2 + u*log q ≤ L*c*log 3) (hpL : 34.5 ≤ log q)
    (hp : feasible82 c w L) : False := by
  obtain ⟨W,H,K,r,R,D,k,F,P⟩ := hp
  let a := ⌊log q / (2*log 2)⌋₊
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hq0 : 0 < log q := by linarith only [hpL]
  have ha : (a:ℝ)*log 2 ≤ 0.5*log q := by
    have H : (a:ℝ) ≤ log q / (2*log 2) := Nat.floor_le (by positivity)
    linarith only [(le_div_iff₀ (by positivity)).mp H]
  have hlo : 0.479*log q ≤ a*log 2 := by
    have H : log q / (2*log 2) < (a:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [(div_lt_iff₀ (by positivity)).mp H,log_two_lt_d9,hpL]
  have hhi : (a:ℝ)*log 2 ≤ 0.521*log q := by linarith only [ha,hq0]
  obtain ⟨hK,hJ,hn,hs,hh⟩ := techo82 P hw hq hc hL he hz hz' a ha
  let e : Fin (W*K) ≃ Fin W × Fin K := finProdFinEquiv.symm
  obtain ⟨l,m,Z,A,hZ,hA,hM,htop⟩ :=
    firma82 a hlo hhi (by omega : 0 < q) hb ho htu hn P.hh P.hw hK hJ e F P.hf hs
  obtain ⟨G,f,hi,hd⟩ := weights82 (@col80) ho h3 hu h e l m
  rw [hM] at hd
  have he' := N20.logBound Nat.prime_three hZ hA hd
  rw [← Finset.mul_sum,Nat.cast_mul,N20.rows e] at he'
  simp only [Nat.cast_ofNat] at he'
  have hl := log_pos (by norm_num : (1:ℝ) < 3)
  have ht := (htop.trans hh).trans_lt (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right P.hgap (show 0 < (K:ℝ)^2 by positivity)) hl)
  have hwgt := energy82 P.hlo P.hr P.hk P.hK hi
  linarith only [ht,he',mul_le_mul_of_nonneg_right hwgt hl.le]

end Stage82
#print axioms Stage82.close82
