import Assignment33
import Coste33
namespace Cubic850.N32.Corners33
open Finset Set Real Momentos26
set_option maxHeartbeats 1500000
theorem factorialSum {n : ℕ} (i : Fin 10) (hn : 334 ≤ n)
    (hP : ∀ k : Fin 7,1 ≤ (F i:ℝ)/(aq k:ℝ) ∧
        ((F i:ℝ)/(aq k:ℝ))^1000 ≤ (2:ℝ)^(logpowers i k)) :
    let K : ℝ := 100*n
    (∑ k : Fin 7, ((sizes n k:ℝ)*((sizes n k:ℝ)-1)/2*
        (log (2*(F i:ℝ)*K)-log 2-log (ρ:ℝ)) -
      (sizes n k:ℝ)*log (1-(ρ:ℝ)) - ∑ f : Fin (sizes n k), log (f.val.factorial:ℝ))) ≤
        K^2*log 2*((fac i:ℝ)+(par:ℝ)+56/33400) := by
  dsimp only
  let K : ℝ := 100*n
  have hK : 33400 ≤ K := by
    have HN : 334≤(n:ℝ) := by exact_mod_cast hn
    dsimp [K]
    linarith
  have hK0 : 0 < K := by linarith
  have hα (k : Fin 7) : 0 < (aq k:ℝ) := by fin_cases k <;> norm_num [aq]
  have hF (k : Fin 7) : 0 < (F i:ℝ)/(aq k:ℝ) := lt_of_lt_of_le zero_lt_one (hP k).1
  have hmin (k : Fin 7) : 4096 ≤ sizes n k := by
    fin_cases k <;> norm_num [sizes] <;> omega
  have H := sum_le_sum (s:=(univ : Finset (Fin 7))) (fun k _ =>
    Momentos26.Cert11.factorialTermSave (sizes n k) (hmin k) hK0 (hα k) (sizesAlpha n k) (hP k).1
      (Momentos26.Cert11.log_ratio (hF k) (hP k).2) (by positivity : 0 ≤ (logpowers i k:ℝ)/1000))
  simp only [sum_add_distrib,←mul_sum] at H 
  have hsum : (∑ k : Fin 7, (aq k:ℝ)) = 7 := by norm_num [Fin.sum_univ_succ,aq]
  have H' : (∑ k : Fin 7,8*(aq k:ℝ)*K*log 2) = 56*K*log 2 := by
    simp_rw [show ∀ x : ℝ,8*x*K*log 2=(8*K*log 2)*x from fun _ => by ring,←mul_sum,hsum]
    ring
  have hf : (fac i:ℝ) = ∑ k : Fin 7, (aq k:ℝ)^2/2*((logpowers i k:ℝ)/1000+3/(2*(Lg:ℝ))) := by
    unfold fac;push_cast;rfl
  have hp : (par:ℝ) = ∑ k : Fin 7,(aq k:ℝ)^2*(1/(ρ:ℝ)-1)/(2*(Lg:ℝ)) := by
    unfold par;push_cast;rw [sum_mul,sum_div]
  have hd : 56*K*log 2 ≤ K^2*log 2*(56/33400) := by
    have H := mul_le_mul_of_nonneg_right hK (show 0 ≤ K*log 2 by positivity)
    linarith only [H]
  rw [H'] at H
  rw [show Momentos26.Cert11.ρ = ρ by rfl,show Momentos26.Cert11.L = Lg by rfl] at H
  rw [←hf,←hp] at H
  change _ ≤ K^2*log 2*((fac i:ℝ)+(par:ℝ)+56/33400)
  linarith only [H,hd]



theorem slabExists {T : ℝ} (hlo : 0.03 ≤ T) (hhi : T ≤ 0.22) :
    ∃ i : Fin 10,T ∈ Icc (low i:ℝ) (high i:ℝ) := by
  by_cases h0 : T ≤ 35/1000
  · refine ⟨0,?_⟩
    have hl : (low (0:Fin 10):ℚ)=30/1000 := by native_decide
    have hu : (high (0:Fin 10):ℚ)=35/1000 := by native_decide
    have hl' : (low (0:Fin 10):ℝ)=30/1000 := by rw [hl]; norm_num
    have hu' : (high (0:Fin 10):ℝ)=35/1000 := by rw [hu]; norm_num
    rw [hl',hu']
    constructor <;> linarith
  by_cases h1 : T ≤ 40/1000
  · refine ⟨1,?_⟩
    have hl : (low (1:Fin 10):ℚ)=35/1000 := by native_decide
    have hu : (high (1:Fin 10):ℚ)=40/1000 := by native_decide
    have hl' : (low (1:Fin 10):ℝ)=35/1000 := by rw [hl]; norm_num
    have hu' : (high (1:Fin 10):ℝ)=40/1000 := by rw [hu]; norm_num
    rw [hl',hu']
    constructor <;> linarith
  by_cases h2 : T ≤ 50/1000
  · refine ⟨2,?_⟩
    have hl : (low (2:Fin 10):ℚ)=40/1000 := by native_decide
    have hu : (high (2:Fin 10):ℚ)=50/1000 := by native_decide
    have hl' : (low (2:Fin 10):ℝ)=40/1000 := by rw [hl]; norm_num
    have hu' : (high (2:Fin 10):ℝ)=50/1000 := by rw [hu]; norm_num
    rw [hl',hu']
    constructor <;> linarith
  by_cases h3 : T ≤ 60/1000
  · refine ⟨3,?_⟩
    have hl : (low (3:Fin 10):ℚ)=50/1000 := by native_decide
    have hu : (high (3:Fin 10):ℚ)=60/1000 := by native_decide
    have hl' : (low (3:Fin 10):ℝ)=50/1000 := by rw [hl]; norm_num
    have hu' : (high (3:Fin 10):ℝ)=60/1000 := by rw [hu]; norm_num
    rw [hl',hu']
    constructor <;> linarith
  by_cases h4 : T ≤ 80/1000
  · refine ⟨4,?_⟩
    have hl : (low (4:Fin 10):ℚ)=60/1000 := by native_decide
    have hu : (high (4:Fin 10):ℚ)=80/1000 := by native_decide
    have hl' : (low (4:Fin 10):ℝ)=60/1000 := by rw [hl]; norm_num
    have hu' : (high (4:Fin 10):ℝ)=80/1000 := by rw [hu]; norm_num
    rw [hl',hu']
    constructor <;> linarith
  by_cases h5 : T ≤ 100/1000
  · refine ⟨5,?_⟩
    have hl : (low (5:Fin 10):ℚ)=80/1000 := by native_decide
    have hu : (high (5:Fin 10):ℚ)=100/1000 := by native_decide
    have hl' : (low (5:Fin 10):ℝ)=80/1000 := by rw [hl]; norm_num
    have hu' : (high (5:Fin 10):ℝ)=100/1000 := by rw [hu]; norm_num
    rw [hl',hu']
    constructor <;> linarith
  by_cases h6 : T ≤ 120/1000
  · refine ⟨6,?_⟩
    have hl : (low (6:Fin 10):ℚ)=100/1000 := by native_decide
    have hu : (high (6:Fin 10):ℚ)=120/1000 := by native_decide
    have hl' : (low (6:Fin 10):ℝ)=100/1000 := by rw [hl]; norm_num
    have hu' : (high (6:Fin 10):ℝ)=120/1000 := by rw [hu]; norm_num
    rw [hl',hu']
    constructor <;> linarith
  by_cases h7 : T ≤ 150/1000
  · refine ⟨7,?_⟩
    have hl : (low (7:Fin 10):ℚ)=120/1000 := by native_decide
    have hu : (high (7:Fin 10):ℚ)=150/1000 := by native_decide
    have hl' : (low (7:Fin 10):ℝ)=120/1000 := by rw [hl]; norm_num
    have hu' : (high (7:Fin 10):ℝ)=150/1000 := by rw [hu]; norm_num
    rw [hl',hu']
    constructor <;> linarith
  by_cases h8 : T ≤ 180/1000
  · refine ⟨8,?_⟩
    have hl : (low (8:Fin 10):ℚ)=150/1000 := by native_decide
    have hu : (high (8:Fin 10):ℚ)=180/1000 := by native_decide
    have hl' : (low (8:Fin 10):ℝ)=150/1000 := by rw [hl]; norm_num
    have hu' : (high (8:Fin 10):ℝ)=180/1000 := by rw [hu]; norm_num
    rw [hl',hu']
    constructor <;> linarith
  refine ⟨9,?_⟩
  have hl : (low (9:Fin 10):ℚ)=180/1000 := by native_decide
  have hu : (high (9:Fin 10):ℚ)=220/1000 := by native_decide
  have hl' : (low (9:Fin 10):ℝ)=180/1000 := by rw [hl]; norm_num
  have hu' : (high (9:Fin 10):ℝ)=220/1000 := by rw [hu]; norm_num
  rw [hl',hu']
  constructor <;> linarith

theorem mix_parameter {R T : ℝ} (hr : R ∈ Icc (11.69:ℝ) 11.725)
    (ht : 0.03 ≤ T) (ht' : T ≤ 0.22) :
    ∃ (i : Fin 10) (p v : ℝ), p ∈ Icc (0:ℝ) 1 ∧ v ∈ Icc (0:ℝ) 1 ∧
        Rmix p=R ∧ Tmix i v=T := by
  obtain ⟨i,hi⟩ := slabExists ht ht'
  let p := (R-11.69)/0.035
  let v := (T-(low i:ℝ))/((high i:ℝ)-(low i:ℝ))
  have hd : 0 < (high i:ℝ)-(low i:ℝ) := sub_pos.mpr (bounds i).2.1
  have hp : p ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hr.1) (by norm_num)
    · apply (div_le_iff₀ (by norm_num : (0:ℝ)<0.035)).mpr
      linarith [hr.2]
  have hv : v ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hi.1) hd.le
    · apply (div_le_iff₀ hd).mpr
      linarith [hi.2]
  refine ⟨i,p,v,hp,hv,?_,?_⟩
  · rw [Rmix_eq];unfold mix p;ring
  · rw [Tmix_eq];unfold mix v;field_simp;ring

theorem parameterMain {n t q c : ℕ} (hn : 334 ≤ n)
    (hc : 1169*n ≤ c) (hcU : c < 1169*(n+1))
    (hbudget : 15*log q+((t:ℝ)+15)/2*log 3 ≤ (c:ℝ)*log 2)
    (hT0 : 0.03 ≤ (t:ℝ)/(100*n:ℝ)) (hT1 : (t:ℝ)/(100*n:ℝ) ≤ 0.22) :
    ∃ (i : Fin 10) (p v : ℝ), p ∈ Icc (0:ℝ) 1 ∧ v ∈ Icc (0:ℝ) 1 ∧
        Rmix p=(c:ℝ)/(100*n:ℝ) ∧ Tmix i v=(t:ℝ)/(100*n:ℝ) ∧
        0 ≤ Ar (Rmix p) (Tmix i v) ∧ log q ≤ Ar (Rmix p) (Tmix i v)*(100*n:ℝ)*log 2 := by
  let K : ℝ := 100*n
  have hK : 0 < K := by dsimp [K];positivity
  have hn' : 334≤(n:ℝ) := by exact_mod_cast hn
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  have hcL : 11.69 ≤ (c:ℝ)/K := by
    apply (le_div_iff₀ hK).mpr
    have H : (1169:ℝ)*n ≤ c := by exact_mod_cast hc
    dsimp [K]
    linarith
  have hcU' : (c:ℝ)/K ≤ 11.725 := by
    apply (div_le_iff₀ hK).mpr
    have H : (c:ℝ) < 1169*((n:ℝ)+1) := by exact_mod_cast hcU
    dsimp [K]
    linarith
  obtain ⟨i,p,v,hp,hv,hr,ht⟩ := mix_parameter ⟨hcL,hcU'⟩ hT0 hT1
  refine ⟨i,p,v,hp,hv,hr,ht,?_,?_⟩
  · rw [hr,ht];unfold Ar;linarith
  · rw [hr,ht]
    have H := mul_le_mul_of_nonneg_left N31.log3Sharp (show 0≤(t:ℝ)/2 by positivity)
    have h3 := log_nonneg (by norm_num : (1:ℝ)≤3)
    have HE : Ar ((c:ℝ)/K) ((t:ℝ)/K)*K*log 2 =
        ((c:ℝ)*log 2-(t:ℝ)/2*1.5849624*log 2)/15 := by unfold Ar;field_simp <;> ring
    change log q ≤ Ar ((c:ℝ)/K) ((t:ℝ)/K)*K*log 2
    rw [HE]
    linarith only [hbudget,H,h3]

end Cubic850.N32.Corners33
