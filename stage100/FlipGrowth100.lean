import Cross99
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Stage100
set_option maxHeartbeats 1500000

private theorem swapPow {m n : ℕ} (hm : 3≤m) (hn : m≤n) :
    n^m≤m^n := by
  have hm' : (3:ℝ)≤m := by exact_mod_cast hm
  have hn' : (m:ℝ)≤n := by exact_mod_cast hn
  have mp : (0:ℝ)<m := by linarith
  have np : (0:ℝ)<n := by linarith
  have h : Real.exp 1 ≤ (m:ℝ) := by linarith [Real.exp_one_lt_d9]
  have hlog := Real.log_le_sub_one_of_pos (div_pos np mp)
  rw [Real.log_div np.ne' mp.ne',le_sub_iff_add_le,le_div_iff₀ mp] at hlog
  have h1 := (Real.le_log_iff_exp_le mp).mpr h
  have ht : (n:ℝ)^m≤(m:ℝ)^n := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    nlinarith only [hlog, mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hn')]
  exact_mod_cast ht

private theorem growth {c : ℕ} (hc : 64≤c) : (2*c^2)^4 < 2^c := by
  induction c, hc using Nat.le_induction with
  | base => decide
  | succ c hc ih =>
    rw [pow_succ 2 c]
    have h := Nat.pow_le_pow_left (by omega : 16*(c+1)≤17*c) 8
    rw [mul_pow,mul_pow] at h
    have := Nat.zero_le (c^8)
    linarith only [h,ih,this]

theorem sizeEst100 {a A B c : ℕ} (hc : 64≤c) (hA : 3≤A) (hac : A≤2*c+1) (hb : B≤a*A)
    (he : A^a+1≤(A+1)*B^c) : a≤c^2 ∧ 2*B≤c^3 := by
  have H (k : ℕ) (hk : a^c ≤ A^k) : a≤k+c+2 := by
    have hz := Nat.pow_le_pow_left hb c
    rw [mul_pow] at hz
    have h := Nat.mul_le_mul (by nlinarith : A+1≤A^2) (hz.trans (Nat.mul_le_mul_right _ hk))
    rw [←pow_add,←pow_add] at h
    have := (Nat.pow_le_pow_iff_right (by omega : 1<A)).mp ((by omega : A^a≤(A+1)*B^c).trans h)
    omega
  have hl : a≤c^2 := by
    by_contra! hh
    have hs := swapPow (by nlinarith : 3≤c^2) hh.le
    have hg : (c^2)^4 < A^c :=
      (Nat.pow_le_pow_left (by omega : c^2≤2*c^2) _).trans_lt
        ((growth hc).trans_le (Nat.pow_le_pow_left (by omega) _))
    have ha : a^c≤A^(a/4+1) := by
      apply (Nat.pow_le_pow_iff_left (by positivity : 4*c≠0)).mp
      rw [←pow_mul,←pow_mul]
      calc
        _ = (a^(c^2))^4 := by rw [←pow_mul]; ring_nf
        _ ≤ ((c^2)^a)^4 := Nat.pow_le_pow_left hs _
        _ = ((c^2)^4)^a := by rw [←pow_mul,←pow_mul (c^2) 4 a,mul_comm a]
        _ ≤ (A^c)^a := Nat.pow_le_pow_left hg.le _
        _ ≤ _ := by
          rw [←pow_mul]
          apply Nat.pow_le_pow_right (by omega)
          nlinarith [Nat.mul_le_mul_left c (by omega : a≤(a/4+1)*4)]
    have := H _ ha
    nlinarith [show 4*(a/4)≤a by omega]
  refine ⟨hl,?_⟩
  by_cases h : c≤2*A
  · have hh : a≤A^4 := by
      calc
        _ ≤ (A^2)^2 := hl.trans (Nat.pow_le_pow_left (by nlinarith : c≤A^2) 2)
        _ = _ := by ring
    have hhh := Nat.pow_le_pow_left hh c
    rw [←pow_mul] at hhh
    have := H _ hhh
    have hca := hac
    nlinarith [Nat.mul_le_mul (by omega : a≤5*c+2) hca,
      Nat.mul_le_mul_left (c^2) hc]
  nlinarith [Nat.mul_le_mul hl (by omega : 2*A≤c)]

theorem compositeEst100 {a A B c q h : ℕ} (hc : 64≤c) (hA : 3≤A) (hac : A≤2*c+1)
    (hb : B≤a*A) (he : A^a+1=(A+1)*B^c) (hq : 3≤q) (hh : 2*h<q)
    (h3 : 3*h≤a) (ht : q^c≤a*(A^h+1)) : False := by
  obtain ⟨hl,hu⟩ := sizeEst100 hc hA hac hb he.le
  have hp : 0<A^h := by positivity
  have hq' : q^c≤2*c^2*A^h := by
    nlinarith only [ht,hp,hl,Nat.mul_le_mul_right (A^h) hl, Nat.mul_le_mul_left (c^2) hp]
  have hg := growth hc
  by_cases hqc : q≤c
  · have hm := Nat.pow_le_pow_left (swapPow hq hqc) 3
    have hm' := Nat.pow_le_pow_left (show 2≤q by omega) c
    have hw : (A^h)^4≤(c^q)^3 := by
      calc
        _ = (A^2)^(2*h) := by rw [←pow_mul,←pow_mul]; ring_nf
        _ ≤ (c^3)^(2*h) := by
          apply Nat.pow_le_pow_left
          nlinarith [Nat.pow_le_pow_left hac 2, Nat.mul_le_mul_left (c^2) hc]
        _ ≤ (c^3)^q := Nat.pow_le_pow_right (by positivity) hh.le
        _ = _ := by rw [←pow_mul,←pow_mul c q 3,mul_comm]
    have hr := Nat.mul_lt_mul_of_lt_of_le (hg.trans_le hm') (hw.trans hm) (by positivity : 0<(q^c)^3)
    have hx := Nat.pow_le_pow_left hq' 4
    rw [mul_pow] at hx
    rw [show (q^c)^4=q^c*(q^c)^3 by ring] at hx
    omega
  have hs : (2*c^2)^3*(A+1)<2^c := by
    rw [show (2*c^2)^4=(2*c^2)^3*(2*c^2) by ring] at hg
    exact (Nat.mul_le_mul_left _ (by nlinarith : A+1≤2*c^2)).trans_lt hg
  have hh' : (A^h)^3 ≤ (A+1)*B^c := by
    rw [←he,←pow_mul,mul_comm h]
    exact (Nat.pow_le_pow_right (by omega) h3).trans (by omega)
  have hBp : 0<B^c := by
    by_contra! h
    rw [show B^c=0 by omega,mul_zero] at he
    omega
  have hz := Nat.pow_le_pow_left hq' 3
  rw [mul_pow,←pow_mul,mul_comm c,pow_mul] at hz
  have ht' := (hz.trans (Nat.mul_le_mul_left _ hh')).trans_lt (by
    rw [←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hs hBp : _ < 2^c*B^c)
  rw [←mul_pow] at ht'
  exact (not_lt.mpr (Nat.pow_le_pow_left (hu.trans
    (Nat.pow_le_pow_left (by omega : c≤q) 3)) c)) ht'

end Stage100
