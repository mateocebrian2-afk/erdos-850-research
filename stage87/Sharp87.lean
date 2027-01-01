import Prime87

open Finset Nat
namespace Stage87
open Cheby

/-! Dos iteraciones del cociente de Chebyshev para la cola del primorial. -/
private lemma primorial_ratio {s u : ℕ} (hu : 2 ≤ u) (hs : s ≤ 6*u) :
    primorial (5*s) * V u ≤ primorial (5*u) * U u := by
  have hd : V u ∣ U u := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hpk
    letI : Fact p.Prime := ⟨hp⟩
    rw [padicValNat_dvd_iff_le (Upos _).ne']
    rw [padicValNat_dvd_iff_le (Vpos _).ne'] at hpk
    exact hpk.trans (vpBounds p u).1
  obtain ⟨r, hr⟩ := hd
  have hrp : 0 < r := by
    have H := Upos u
    rw [hr] at H
    exact Nat.pos_of_mul_pos_left H
  have hd' : primorial (5*s) ∣ primorial (5*u) * r := by
    refine prod_primes_dvd _ (fun _ hk => (mem_filter.mp hk).2.prime) ?_
    intro p hp
    have hp' := (mem_filter.mp hp).2
    have hp'' := mem_range.mp (mem_filter.mp hp).1
    letI : Fact p.Prime := ⟨hp'⟩
    by_cases h : p ≤ 5*u
    · exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id
        (mem_filter.mpr ⟨mem_range.mpr (by omega : p < 5*u+1),hp'⟩)) _
    apply dvd_mul_of_dvd_right
    have hlog : Nat.log p (30*u) < 2 := by
      apply Nat.log_lt_of_lt_pow (by omega)
      nlinarith
    have hl := vpLarge hlog (by omega) (by omega)
    rw [hr, padicValNat.mul (Vpos _).ne' hrp.ne'] at hl
    have : p^1 ∣ r := (padicValNat_dvd_iff_le hrp.ne').mpr (by omega)
    simpa using this
  have he := Nat.le_of_dvd (Nat.mul_pos (primorial_pos _) hrp) hd'
  rw [hr, show primorial (5*u) * (V u * r) = primorial (5*u) * r * V u by ring]
  exact Nat.mul_le_mul_right _ he

private lemma logprim_step {s u : ℕ} (hu : 2 ≤ u) (hs : s ≤ 6*u) :
    Real.log (primorial (5*s)) ≤ Real.log (primorial (5*u))
       + (u:ℝ)*K + 2*(Real.log (30*u) + 1) := by
  have h := Real.log_le_log
    (show (0:ℝ) < ((primorial (5*s) * V u : ℕ) : ℝ) by
      exact_mod_cast Nat.mul_pos (primorial_pos _) (Vpos _))
    (show ((primorial (5*s) * V u : ℕ) : ℝ) ≤ ((primorial (5*u) * U u : ℕ) : ℝ)
      by exact_mod_cast primorial_ratio hu hs)
  rw [logProd (primorial_pos _) (Vpos _),logProd (primorial_pos _) (Upos _)] at h
  linarith [(boundsRatio (m:=u) (by omega)).2]

private lemma K_sharp : 27.6 ≤ K := by
  have h₁ : 19 * Real.log 2 ≤ 12 * Real.log 3 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2 ^ 19) (by norm_num : (2:ℝ)^19 ≤ 3^12)
    rw [Real.log_pow,Real.log_pow] at h
    norm_num at h
    exact h
  have h₂ : 58 * Real.log 2 ≤ 25 * Real.log 5 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2 ^ 58) (by norm_num : (2:ℝ)^58 ≤ 5^25)
    rw [Real.log_pow,Real.log_pow] at h
    norm_num at h
    exact h
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30:ℝ) = 2*3*5 by norm_num,Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have h15 : Real.log 15 = Real.log 3 + Real.log 5 := by
    rw [show (15:ℝ) = 3*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10:ℝ) = 2*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6:ℝ) = 2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  rw [K,h30,h15,h10,h6]
  linarith [Real.log_two_gt_d9]

private lemma errorSharp {x : ℕ} (hx : 149900 ≤ x) :
    9*(Real.log x + 1) + (Nat.sqrt x : ℝ) * Real.log x ≤ 0.032*x := by
  let k := Nat.sqrt x
  have hk : 387 ≤ k := by
    by_contra! h
    have := Nat.sqrt_lt.mp h
    omega
  have hl : (387 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : (k : ℝ)*(k : ℝ) ≤ x := by exact_mod_cast Nat.sqrt_le x
  have he : (x : ℝ) ≤ ((k : ℝ)+1)^2 := by
    rw [pow_two]
    exact_mod_cast (Nat.lt_succ_sqrt x).le
  have hu := Real.log_le_log (by positivity) he
  rw [Real.log_pow] at hu
  norm_num at hu
  have ha := logQuot (show 0 < (k : ℝ) + 1 by positivity) (show (0:ℝ) < 2 ^ 9 by norm_num)
  rw [Real.log_pow] at ha
  norm_num at ha
  have hb : Real.log x ≤ 0.031*k := by linarith [Real.log_two_lt_d9]
  have hc := mul_le_mul_of_nonneg_left hb (show 0 ≤ (k : ℝ) by positivity)
  have hd := mul_le_mul_of_nonneg_left hl (show 0 ≤ (k : ℝ) by positivity)
  change 9*(Real.log x + 1) + (k : ℝ) * Real.log x ≤ 0.032*x
  linarith

theorem log_window_sharp {n : ℕ} (hn : 10^5 ≤ n) :
    0.225 * (n : ℝ) ≤ Real.log ((∏ p ∈ (Finset.Ioc n ((3*n-1)/2)).filter Nat.Prime, p : ℕ) : ℝ) := by
  let m := (3*n-1)/60
  let s := (n+29)/30
  have hs : 0 < s := by unfold s; omega
  have hm : 0 < m := by unfold m; omega
  have hms : s ≤ m := by unfold s m; omega
  have hl : n ≤ 30*s := by unfold s; omega
  have hu : 30*m ≤ (3*n-1)/2 := by unfold m; omega
  have hx : 149900 ≤ 30*m := by unfold m; omega
  have hmain : Real.log ((U m * V s : ℕ) : ℝ) ≤
      Real.log ((V m * U s * (primorial (5*s) * window n * small m) : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast Nat.mul_pos (Upos m) (Vpos s))
      (by exact_mod_cast mainBound hs hms hl hu)
  have hp := primorial_pos (5*s)
  have hw := windowPos n
  have ha := smallPos m
  rw [logProd (Upos m) (Vpos s), logProd (Nat.mul_pos (Vpos m) (Upos s))
    (Nat.mul_pos (Nat.mul_pos hp hw) ha), logProd (Vpos m) (Upos s),
    logProd (Nat.mul_pos hp hw) ha, logProd hp hw] at hmain
  have hlog : Real.log (30*(s:ℝ)) ≤ Real.log (30*(m:ℝ)) := by
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 30 hms)
  let u := (s+5)/6
  let v := (u+5)/6
  have hu' : 2 ≤ u := by unfold u s; omega
  have hv : 2 ≤ v := by unfold v u s; omega
  have hus : u ≤ s := by unfold u; omega
  have hvu : v ≤ u := by unfold v; omega
  have hsu : s ≤ 6*u := by unfold u; omega
  have huv : u ≤ 6*v := by unfold v; omega
  have hlogu : Real.log (30*(u:ℝ)) ≤ Real.log (30*(s:ℝ)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 30 hus)
  have hlogv : Real.log (30*(v:ℝ)) ≤ Real.log (30*(u:ℝ)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 30 hvu)
  have HE := errorSharp hx
  push_cast at HE
  have hs' : 30*(s:ℝ) ≤ n+29 := by exact_mod_cast (show 30*s ≤ n+29 by unfold s; omega)
  have h1 : 6*(u:ℝ) ≤ s+5 := by exact_mod_cast (show 6*u ≤ s+5 by unfold u; omega)
  have h2 : 6*(v:ℝ) ≤ u+5 := by exact_mod_cast (show 6*v ≤ u+5 by unfold v; omega)
  have hm' : 3*(n:ℝ) ≤ 60*m + 60 := by exact_mod_cast (show 3*n ≤ 60*m+60 by unfold m; omega)
  have hn' : (10:ℝ)^5 ≤ n := by exact_mod_cast hn
  have hK := mul_le_mul_of_nonneg_left K_sharp
    (show 0 ≤ (m:ℝ)-s-u-v by linarith only [hs',h1,h2,hm',hn'])
  change 0.225 * (n:ℝ) ≤ Real.log (window n)
  linarith only [hmain,hlog,hlogu,hlogv,HE,hK,hs',hm',h1,h2,hn', (boundsRatio hm).1,
    (boundsRatio hs).2, logprim_step hu' hsu, logprim_step hv huv,
    primorialBound v,logSmallBound (m := m) (by omega)]

#print axioms log_window_sharp
end Stage87

