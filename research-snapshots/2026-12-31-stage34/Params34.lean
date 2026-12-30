import Assignment34
import Fine33
namespace Cubic850.N32.Corners34
open Finset Set Real Momentos26
set_option maxHeartbeats 1500000
theorem factorialSum {n : ℕ} (i : Fin 16) (hn : 334 ≤ n)
    (hcap : 1/(100*n:ℝ) ≤ (cap i:ℝ))
    (hP : ∀ k : Fin 7,1 ≤ (F i:ℝ)/(aq k:ℝ) ∧
        ((F i:ℝ)/(aq k:ℝ))^100000 ≤ (2:ℝ)^(logpowers i k)) :
    let K : ℝ := 100*n
    (∑ k : Fin 7, ((sizes n k:ℝ)*((sizes n k:ℝ)-1)/2*
        (log (2*(F i:ℝ)*K)-log 2-log (ρ:ℝ)) -
      (sizes n k:ℝ)*log (1-(ρ:ℝ)) - ∑ f : Fin (sizes n k), log (f.val.factorial:ℝ))) ≤
        K^2*log 2*((fac i:ℝ)+(par:ℝ)+56*(cap i:ℝ)) := by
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
    Momentos26.Cert11.factorialTermSaveFine (sizes n k) (L0:=(Lg:ℝ)) (by norm_num [Lg]) (by norm_num [Lg];linarith only [log_two_gt_d9]) (hmin k) hK0 (hα k) (sizesAlpha n k) (hP k).1
      (Momentos26.Cert11.log_ratio_gen (hF k) (by decide : 0<100000) (hP k).2) (by positivity : 0 ≤ (logpowers i k:ℝ)/100000))
  simp only [sum_add_distrib,←mul_sum] at H 
  have hsum : (∑ k : Fin 7, (aq k:ℝ)) = 7 := by norm_num [Fin.sum_univ_succ,aq]
  have H' : (∑ k : Fin 7,8*(aq k:ℝ)*K*log 2) = 56*K*log 2 := by
    simp_rw [show ∀ x : ℝ,8*x*K*log 2=(8*K*log 2)*x from fun _ => by ring,←mul_sum,hsum]
    ring
  have hf : (fac i:ℝ) = ∑ k : Fin 7, (aq k:ℝ)^2/2*((logpowers i k:ℝ)/100000+3/(2*(Lg:ℝ))) := by
    unfold fac;push_cast;rfl
  have hp : (par:ℝ) = ∑ k : Fin 7,(aq k:ℝ)^2*(1/(ρ:ℝ)-1)/(2*(Lg:ℝ)) := by
    unfold par;push_cast;rw [sum_mul,sum_div]
  have hd : 56*K*log 2 ≤ K^2*log 2*(56*(cap i:ℝ)) := by
    have H := mul_le_mul_of_nonneg_right hcap (show 0 ≤ 56*K^2*log 2 by positivity)
    change 1/K*(56*K^2*log 2) ≤ _ at H
    have hE : 1/K*(56*K^2*log 2)=56*K*log 2 := by field_simp
    rw [hE] at H
    linarith only [H]
  rw [H'] at H
  rw [show Momentos26.Cert11.ρ = ρ by rfl] at H
  norm_num only [Nat.cast_ofNat] at H
  rw [←hf,←hp] at H
  change _ ≤ K^2*log 2*((fac i:ℝ)+(par:ℝ)+56*(cap i:ℝ))
  linarith only [H,hd]



theorem slabExists {T : ℝ} (hlo : 0 ≤ T) (hhi : T ≤ 0.03) :
    ∃ i : Fin 16,T ∈ Icc (low i:ℝ) (high i:ℝ) := by
  by_cases h0 : T ≤ 1/1000
  · refine ⟨0,?_⟩
    have hl : (low (0:Fin 16):ℚ)=0/1000 := by native_decide
    have hu : (high (0:Fin 16):ℚ)=1/1000 := by native_decide
    have hl' : (low (0:Fin 16):ℝ)=0/1000 := by rw [hl]; norm_num
    have hu' : (high (0:Fin 16):ℝ)=1/1000 := by rw [hu]; norm_num
    rw [hl',hu']
    constructor <;> linarith
  by_cases h1 : T ≤ 2/1000
  · refine ⟨1,?_⟩
    have hl : (low (1:Fin 16):ℚ)=1/1000 := by native_decide
    have hu : (high (1:Fin 16):ℚ)=2/1000 := by native_decide
    have hl' : (low (1:Fin 16):ℝ)=1/1000 := by rw [hl]; norm_num
    have hu' : (high (1:Fin 16):ℝ)=2/1000 := by rw [hu]; norm_num
    rw [hl',hu']
    constructor <;> linarith
  by_cases h2 : T ≤ 3/1000
  · refine ⟨2,?_⟩
    have hl : (low (2:Fin 16):ℚ)=2/1000 := by native_decide
    have hu : (high (2:Fin 16):ℚ)=3/1000 := by native_decide
    have hl' : (low (2:Fin 16):ℝ)=2/1000 := by rw [hl]; norm_num
    have hu' : (high (2:Fin 16):ℝ)=3/1000 := by rw [hu]; norm_num
    rw [hl',hu']
    constructor <;> linarith
  by_cases h3 : T ≤ 4/1000
  · refine ⟨3,?_⟩
    have hl : (low (3:Fin 16):ℚ)=3/1000 := by native_decide
    have hu : (high (3:Fin 16):ℚ)=4/1000 := by native_decide
    have hl' : (low (3:Fin 16):ℝ)=3/1000 := by rw [hl]; norm_num
    have hu' : (high (3:Fin 16):ℝ)=4/1000 := by rw [hu]; norm_num
    rw [hl',hu']
    constructor <;> linarith
  by_cases h4 : T ≤ 5/1000
  · refine ⟨4,?_⟩
    have hl : (low (4:Fin 16):ℚ)=4/1000 := by native_decide
    have hu : (high (4:Fin 16):ℚ)=5/1000 := by native_decide
    have hl' : (low (4:Fin 16):ℝ)=4/1000 := by rw [hl]; norm_num
    have hu' : (high (4:Fin 16):ℝ)=5/1000 := by rw [hu]; norm_num
    rw [hl',hu']
    constructor <;> linarith
  by_cases h5 : T ≤ 6/1000
  · refine ⟨5,?_⟩
    have hl : (low (5:Fin 16):ℚ)=5/1000 := by native_decide
    have hu : (high (5:Fin 16):ℚ)=6/1000 := by native_decide
    have hl' : (low (5:Fin 16):ℝ)=5/1000 := by rw [hl]; norm_num
    have hu' : (high (5:Fin 16):ℝ)=6/1000 := by rw [hu]; norm_num
    rw [hl',hu']
    constructor <;> linarith
  by_cases h6 : T ≤ 7/1000
  · refine ⟨6,?_⟩
    have hl : (low (6:Fin 16):ℚ)=6/1000 := by native_decide
    have hu : (high (6:Fin 16):ℚ)=7/1000 := by native_decide
    have hl' : (low (6:Fin 16):ℝ)=6/1000 := by rw [hl]; norm_num
    have hu' : (high (6:Fin 16):ℝ)=7/1000 := by rw [hu]; norm_num
    rw [hl',hu']
    constructor <;> linarith
  by_cases h7 : T ≤ 8/1000
  · refine ⟨7,?_⟩
    have hl : (low (7:Fin 16):ℚ)=7/1000 := by native_decide
    have hu : (high (7:Fin 16):ℚ)=8/1000 := by native_decide
    have hl' : (low (7:Fin 16):ℝ)=7/1000 := by rw [hl]; norm_num
    have hu' : (high (7:Fin 16):ℝ)=8/1000 := by rw [hu]; norm_num
    rw [hl',hu']
    constructor <;> linarith
  by_cases h8 : T ≤ 9/1000
  · refine ⟨8,?_⟩
    have hl : (low (8:Fin 16):ℚ)=8/1000 := by native_decide
    have hu : (high (8:Fin 16):ℚ)=9/1000 := by native_decide
    have hl' : (low (8:Fin 16):ℝ)=8/1000 := by rw [hl]; norm_num
    have hu' : (high (8:Fin 16):ℝ)=9/1000 := by rw [hu]; norm_num
    rw [hl',hu']
    constructor <;> linarith
  by_cases h9 : T ≤ 11/1000
  · refine ⟨9,?_⟩
    have hl : (low (9:Fin 16):ℚ)=9/1000 := by native_decide
    have hu : (high (9:Fin 16):ℚ)=11/1000 := by native_decide
    have hl' : (low (9:Fin 16):ℝ)=9/1000 := by rw [hl]; norm_num
    have hu' : (high (9:Fin 16):ℝ)=11/1000 := by rw [hu]; norm_num
    rw [hl',hu']
    constructor <;> linarith
  by_cases h10 : T ≤ 13/1000
  · refine ⟨10,?_⟩
    have hl : (low (10:Fin 16):ℚ)=11/1000 := by native_decide
    have hu : (high (10:Fin 16):ℚ)=13/1000 := by native_decide
    have hl' : (low (10:Fin 16):ℝ)=11/1000 := by rw [hl]; norm_num
    have hu' : (high (10:Fin 16):ℝ)=13/1000 := by rw [hu]; norm_num
    rw [hl',hu']
    constructor <;> linarith
  by_cases h11 : T ≤ 15/1000
  · refine ⟨11,?_⟩
    have hl : (low (11:Fin 16):ℚ)=13/1000 := by native_decide
    have hu : (high (11:Fin 16):ℚ)=15/1000 := by native_decide
    have hl' : (low (11:Fin 16):ℝ)=13/1000 := by rw [hl]; norm_num
    have hu' : (high (11:Fin 16):ℝ)=15/1000 := by rw [hu]; norm_num
    rw [hl',hu']
    constructor <;> linarith
  by_cases h12 : T ≤ 18/1000
  · refine ⟨12,?_⟩
    have hl : (low (12:Fin 16):ℚ)=15/1000 := by native_decide
    have hu : (high (12:Fin 16):ℚ)=18/1000 := by native_decide
    have hl' : (low (12:Fin 16):ℝ)=15/1000 := by rw [hl]; norm_num
    have hu' : (high (12:Fin 16):ℝ)=18/1000 := by rw [hu]; norm_num
    rw [hl',hu']
    constructor <;> linarith
  by_cases h13 : T ≤ 21/1000
  · refine ⟨13,?_⟩
    have hl : (low (13:Fin 16):ℚ)=18/1000 := by native_decide
    have hu : (high (13:Fin 16):ℚ)=21/1000 := by native_decide
    have hl' : (low (13:Fin 16):ℝ)=18/1000 := by rw [hl]; norm_num
    have hu' : (high (13:Fin 16):ℝ)=21/1000 := by rw [hu]; norm_num
    rw [hl',hu']
    constructor <;> linarith
  by_cases h14 : T ≤ 25/1000
  · refine ⟨14,?_⟩
    have hl : (low (14:Fin 16):ℚ)=21/1000 := by native_decide
    have hu : (high (14:Fin 16):ℚ)=25/1000 := by native_decide
    have hl' : (low (14:Fin 16):ℝ)=21/1000 := by rw [hl]; norm_num
    have hu' : (high (14:Fin 16):ℝ)=25/1000 := by rw [hu]; norm_num
    rw [hl',hu']
    constructor <;> linarith
  refine ⟨15,?_⟩
  have hl : (low (15:Fin 16):ℚ)=25/1000 := by native_decide
  have hu : (high (15:Fin 16):ℚ)=30/1000 := by native_decide
  have hl' : (low (15:Fin 16):ℝ)=25/1000 := by rw [hl]; norm_num
  have hu' : (high (15:Fin 16):ℝ)=30/1000 := by rw [hu]; norm_num
  rw [hl',hu']
  constructor <;> linarith

theorem cap_cast (i : Fin 16) : (cap i:ℝ)=min (1/33400) ((high i:ℝ)/263) := by
  unfold cap
  push_cast
  norm_num
theorem rhigh_cast (i : Fin 16) : (rhigh i:ℝ)=11.69+min 0.035 (1169*(high i:ℝ)/263) := by
  unfold rhigh
  push_cast
  norm_num

theorem mix_parameter {R T : ℝ} (i : Fin 16) (hr : R ∈ Icc (11.69:ℝ) (rhigh i:ℝ))
    (ht : T ∈ Icc (low i:ℝ) (high i:ℝ)) :
    ∃ p v : ℝ, p ∈ Icc (0:ℝ) 1 ∧ v ∈ Icc (0:ℝ) 1 ∧ Rmix i p=R ∧ Tmix i v=T := by
  let p := (R-11.69)/((rhigh i:ℝ)-11.69)
  let v := (T-(low i:ℝ))/((high i:ℝ)-(low i:ℝ))
  have hr' : (11.69:ℝ)<(rhigh i:ℝ) := by
    have hh : ((11.69:ℚ):ℝ)<(rhigh i:ℝ) := by exact_mod_cast rhigh_pos i
    norm_num at hh ⊢
    exact hh
  have hp0 : 0<(rhigh i:ℝ)-11.69 := sub_pos.mpr hr'
  have hv0 : 0<(high i:ℝ)-(low i:ℝ) := sub_pos.mpr (bounds i).2.1
  have hp : p ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hr.1) hp0.le
    · apply (div_le_iff₀ hp0).mpr
      linarith [hr.2]
  have hv : v ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr ht.1) hv0.le
    · apply (div_le_iff₀ hv0).mpr
      linarith [ht.2]
  refine ⟨p,v,hp,hv,?_,?_⟩
  · rw [Rmix_eq];unfold mix p;field_simp;ring
  · rw [Tmix_eq];unfold mix v;field_simp;ring

theorem parameterMain {n t q c : ℕ} (hn : 334 ≤ n)
    (hc : 1169*n ≤ c) (hcU : c < 1169*(n+1)) (htMin : 263≤t)
    (hbudget : 15*log q+((t:ℝ)+15)/2*log 3 ≤ (c:ℝ)*log 2)
    (hT1 : (t:ℝ)/(100*n:ℝ) ≤ 0.03) :
    ∃ (i : Fin 16) (p v : ℝ), p ∈ Icc (0:ℝ) 1 ∧ v ∈ Icc (0:ℝ) 1 ∧
        Rmix i p=(c:ℝ)/(100*n:ℝ) ∧ Tmix i v=(t:ℝ)/(100*n:ℝ) ∧
        0 ≤ Ar (Rmix i p) (Tmix i v) ∧ log q ≤ Ar (Rmix i p) (Tmix i v)*(100*n:ℝ)*log 2 ∧
        1/(100*n:ℝ)≤(cap i:ℝ) := by
  let K : ℝ := 100*n
  have hn' : 334≤(n:ℝ) := by exact_mod_cast hn
  have hK : 0 < K := by dsimp [K];positivity
  have hT0 : 0 ≤ (t:ℝ)/K := by positivity
  obtain ⟨i,hi⟩ := slabExists hT0 hT1
  have hcL : 11.69 ≤ (c:ℝ)/K := by
    apply (le_div_iff₀ hK).mpr
    have H : (1169:ℝ)*n ≤ c := by exact_mod_cast hc
    dsimp [K];linarith
  have hcU' : (c:ℝ)/K ≤ 11.725 := by
    apply (div_le_iff₀ hK).mpr
    have H : (c:ℝ) < 1169*((n:ℝ)+1) := by exact_mod_cast hcU
    dsimp [K];linarith
  have hTcap : 1/K ≤ (high i:ℝ)/263 := by
    have ht' : 263 ≤ (t:ℝ) := by exact_mod_cast htMin
    have H0 : 1/K ≤ ((t:ℝ)/K)/263 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<263)).mpr
      apply (le_div_iff₀ hK).mpr
      field_simp
      linarith
    exact H0.trans (div_le_div_of_nonneg_right hi.2 (by norm_num))
  have hcR : (c:ℝ)/K-11.69 < 1169/K := by
    apply (lt_div_iff₀ hK).mpr
    field_simp
    have H : (c:ℝ) < 1169*((n:ℝ)+1) := by exact_mod_cast hcU
    dsimp [K];linarith
  have hRhi : (c:ℝ)/K≤(rhigh i:ℝ) := by
    rw [rhigh_cast]
    have H := mul_le_mul_of_nonneg_left hTcap (by norm_num : (0:ℝ)≤1169)
    have H' : (c:ℝ)/K-11.69 ≤ 1169*(high i:ℝ)/263 := by
      apply hcR.le.trans
      convert H using 1 <;> ring
    have hh : (c:ℝ)/K-11.69 ≤ min 0.035 (1169*(high i:ℝ)/263) := le_min (by linarith) H'
    linarith only [hh]
  obtain ⟨p,v,hp,hv,hr,ht⟩ := mix_parameter i ⟨hcL,hRhi⟩ hi
  refine ⟨i,p,v,hp,hv,hr,ht,?_,?_,?_⟩
  · rw [hr,ht];unfold Ar;linarith
  · rw [hr,ht]
    have H := mul_le_mul_of_nonneg_left N31.log3Sharp (show 0≤(t:ℝ)/2 by positivity)
    have h3 := log_nonneg (by norm_num : (1:ℝ)≤3)
    have HE : Ar ((c:ℝ)/K) ((t:ℝ)/K)*K*log 2 =
        ((c:ℝ)*log 2-(t:ℝ)/2*1.5849624*log 2)/15 := by unfold Ar;field_simp <;> ring
    change log q ≤ Ar ((c:ℝ)/K) ((t:ℝ)/K)*K*log 2
    rw [HE]
    linarith only [hbudget,H,h3]
  · change 1/K ≤ _
    rw [cap_cast]
    refine le_min ?_ hTcap
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by dsimp [K];linarith)

end Cubic850.N32.Corners34
