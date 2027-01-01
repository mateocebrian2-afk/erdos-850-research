import BrutoD23
import Extremos21
import DBase23

/- Extend the determinant from stage85/SmallVar85.lean by bounding t by
   an independent majorant T ≥ 300. Only the bound on the auxiliary
   integer R and the two height comparisons require the actual t.
   The private box lemmas below are unchanged from stage 85. -/
namespace Stage89
open Cubic850 Cubic850.Dir23 Real
set_option maxHeartbeats 1500000

/- Using u itself as the second size parameter saves a factor t/(10u).
   F bounds the target degree for the determinant; we can take log F =
   max 29 (log L) even when d is much smaller than p. -/
private theorem productCostVar {W L t P A h F u : ℝ} (ht : 300 ≤ t) (hP : 1.38 ≤ P)
    (hA : P ≤ A) (hW : 0 < W) (hW' : W ≤ 2.035*log F)
    (hh0 : 0 ≤ h) (hu0 : 0 < u) (hL : 0.99*L ≤ h*P*u)
    (hR : (log F)^2*u*t*A ≤ 1/25*L) :
    7.4*W^2*A*(1.1*t) ≤ h*P^2 := by
  have ht0 : 0 < t := by linarith
  have hp0 : 0 < P := by linarith
  have ha0 : 0 < A := by linarith
  have hh : W^2 ≤ (2.035 * log F)^2 := pow_le_pow_left₀ hW.le hW' _
  apply le_of_mul_le_mul_right _ hu0
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ A*u*t by positivity),
    hR,hL,mul_le_mul_of_nonneg_left hP (show 0 ≤ h*P*u by positivity),
    show 0 < W^2*A*u*t by positivity]

private theorem archCostVar {W K H J t P A h : ℝ} (ht : 300 ≤ t) (hP : 1.38 ≤ P)
    (hA : P ≤ A) (hP' : P ≤ 1.4) (hW : 58 ≤ W) (hH : 0 < H)
    (hH₁ : 2.7*W*A ≤ H*P) (hH₂ : H*P ≤ 2.72*W*A)
    (hK : 0 ≤ K) (hK₁ : h ≤ W*(K+1)) (hJ : H*J < W*(K+H))
    (hprod : 7.4*W^2*A*(1.1*t) ≤ h*P^2) :
    W ≤ K ∧ H ≤ 0.01*K ∧ H*(1.1*t)+J*A ≤ 0.76*K*P := by
  have ht0 : 0 < t := by linarith
  have hp0 : 0 < P := by linarith
  have ha0 : 0 < A := by linarith
  have hw0 : 0 < W := by linarith
  have hb : P ≤ 1.1*t := by linarith
  have hh : 7.4*W*A*(1.1*t) ≤ (K+1)*P^2 := by
    apply le_of_mul_le_mul_left _ hw0
    linarith only [hprod,mul_le_mul_of_nonneg_right hK₁ (sq_nonneg P)]
  have hwk : 7*W ≤ K := by
    apply le_of_mul_le_mul_right _ (show 0 < P^2 by positivity)
    have h' := mul_le_mul hA hb hp0.le ha0.le
    linarith only [hh,mul_le_mul_of_nonneg_left h' hw0.le,
      mul_le_mul_of_nonneg_right hW (sq_nonneg P),sq_nonneg P]

  have hB : H*(1.1*t) ≤ 0.37*K*P := by
    apply le_of_mul_le_mul_right _ hp0
    linarith only [hh,mul_le_mul_of_nonneg_right hH₂ (show 0 ≤ 1.1*t by positivity),
      mul_le_mul_of_nonneg_right hwk (sq_nonneg P),mul_le_mul_of_nonneg_right hW
        (sq_nonneg P),sq_nonneg P]
  have hhk : H ≤ 0.01*K := by
    apply le_of_mul_le_mul_right _ ht0
    linarith only [hB,mul_le_mul_of_nonneg_left hP' hK,mul_le_mul_of_nonneg_left ht hK,hK]
  have hJ' : J*A ≤ 0.38*K*P := by
    apply le_of_mul_le_mul_left _ hH
    linarith only [mul_lt_mul_of_pos_right hJ ha0,
      mul_le_mul_of_nonneg_right hH₁ hK, mul_le_mul_of_nonneg_right hhk
        (show 0 ≤ W*A by positivity),mul_nonneg hK hp0.le |> fun h => mul_nonneg hH.le h]
  exact ⟨by linarith only [hwk,hW],hhk,by linarith only [hB,hJ',mul_nonneg hK hp0.le]⟩

set_option maxHeartbeats 850000 in
private theorem noBoxVar79 {h i : ℕ} {U V : ℤ} {t L u F : ℝ} (hP : 1.38 ≤ log 4) (hP' : log 4 ≤ 1.4)
    (hu : 1 < |U|) (hv : 0 < |V|) (hu' : (U:ℤ) ≡ 1 [ZMOD (4:ℤ)])
    (hi : (U:ℤ)^i ≡ V [ZMOD (4:ℤ)^h]) (ht : 300 ≤ t)
    (hA : log 4 ≤ log |(U:ℝ)|) (hB : log |(V:ℝ)| ≤ 1.1*t)
    (he : L = (i:ℝ)*log |(U:ℝ)|) (hl : (h:ℝ)*log 4 ≤ L) (hL : 0.99*L ≤ h*log 4*u)
    (hu0 : 0 < u) (hLF : L ≤ F) (hf : 1 ≤ F) (hF : 29 ≤ log F)
    (hR : (log F)^2*u*t*log |(U:ℝ)| ≤ 1/25*L) : False := by
  let W := ⌈2*log F⌉₊
  let H := ⌈2.7*W*log |(U:ℝ)| / log 4⌉₊
  let K := ⌊(h:ℝ)/W⌋₊
  have hp0 : 0 < log 4 := by linarith
  have ha0 : 0 < log |(U:ℝ)| := by linarith
  have hw : 2*log F ≤ W := Nat.le_ceil _
  have hw' : 58 ≤ (W:ℝ) := by linarith
  have hw0 : (0:ℝ)< W := by linarith
  have hw1 : 0 < W := by exact_mod_cast hw0
  have hw'' : (W:ℝ) ≤ 2.035*log F := by
    have hh : (W:ℝ) < 2*log F + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hH₁ : 2.7*W*log |(U:ℝ)| ≤ H*log 4 := (div_le_iff₀ hp0).mp (Nat.le_ceil _)
  have hH₂ : (H:ℝ)*log 4 ≤ 2.72*W*log |(U:ℝ)| := by
    have hh : (H:ℝ) < 2.7*W*log |(U:ℝ)|/log 4 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h'' := (lt_div_iff₀ hp0).mp (sub_lt_iff_lt_add.mpr hh)
    linarith only [h'',mul_le_mul_of_nonneg_right hw' ha0.le,hA,ha0]
  have hH0 : (0:ℝ) < H := pos_of_mul_pos_left
    (lt_of_lt_of_le (by positivity) hH₁) hp0.le
  have hH : 0 < H := by exact_mod_cast hH0
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
  have hK₁ : (h:ℝ) ≤ (W:ℝ)*(K+1) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hw0).mp (Nat.lt_floor_add_one _ ) |>.le
  have hK₂ : (W:ℝ)*K ≤ h := by
    rw [mul_comm]
    exact (le_div_iff₀ hw0).mp (Nat.floor_le (by positivity))
  have hprod := productCostVar ht hP hA hw0 hw'' (Nat.cast_nonneg (α:=ℝ) h) hu0 hL hR
  have hK' : (W:ℝ) ≤ K := (archCostVar ht hP hA hP' hw' hH0 hH₁ hH₂ hK0 hK₁
    (J:=0) (by rw [mul_zero]; positivity) hprod).1
  have hK : W ≤ K := by exact_mod_cast hK'

  have hj : (H:ℝ)*gridHeight W K H < (W:ℝ)*(K+H) := by
    exact_mod_cast (grid_card_bounds hH hw1 (hw1.trans_le hK) (le_refl W)).2.2
  obtain ⟨_,hhk,hcost⟩ := archCostVar ht hP hA hP' hw' hH0 hH₁ hH₂ hK0 hK₁ hj hprod
  have hc : (H:ℝ)*log |(V:ℝ)| + gridHeight W K H*log |(U:ℝ)| ≤ 0.76*K*log 4 :=
    (add_le_add_right (mul_le_mul_of_nonneg_left hB hH0.le) _).trans hcost
  have hk : (1:ℝ) ≤ K := by linarith
  have hj' : (gridHeight W K H:ℝ) ≤ i := by
    apply le_of_mul_le_mul_right _ ha0
    have h' : (K:ℝ) ≤ h := by linarith only [hK₂,mul_le_mul_of_nonneg_right hw' hK0,hK0]
    linarith only [he,hl,hcost,mul_le_mul_of_nonneg_right h' hp0.le,
      mul_nonneg hK0 hp0.le,mul_nonneg hH0.le (show 0 ≤ t by linarith)]
  refine noPlan hP hu hv hu' hi hH hw hK (by exact_mod_cast hK₂)
    (by exact_mod_cast hj') ?_ hf hF ?_ hc
  · linarith only [hj,mul_le_mul_of_nonneg_left hhk hw0.le]
  have hhk' : (H:ℝ) ≤ K := by linarith only [hhk,hK0]
  have hile : (i:ℝ) ≤ F := by
    linarith only [he,hLF,mul_le_mul_of_nonneg_left (hP.trans hA) (Nat.cast_nonneg (α:=ℝ) i),
      Nat.cast_nonneg (α:=ℝ) i]
  linarith only [mul_le_mul_of_nonneg_left hhk' (Nat.cast_nonneg (α:=ℝ) i),
    mul_le_mul_of_nonneg_left hile hK0, mul_le_mul_of_nonneg_right hk
      (show 0 ≤ F by linarith),hj',hile,hf]

private theorem varParameters79 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hca : c<a) :
    Odd d ∧ q < 3^(2*t)*2^(a-c) ∧
    ∃ R : ℕ, 0 < R ∧ R < 3^t ∧ 2^(a-c) ∣ p^d-R := by
  rcases h with ⟨hp,hq,h5,h11,ha,hc,hb,hb0,hd,hr,hu,ho,htu,hx,hy⟩
  obtain ⟨hbin,hbd,_⟩ := extremosFuertes21 hp hq h5 h11 ha hc hb hb0 hd hr hu ho htu hx hy hca
  have hbd' : b ≤ d := by rw [add_mul] at hbd; omega
  obtain ⟨hr1,hod,_,_,_,_,_,_,_,_,_,_,_,hhalf⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc hb hb0 (by omega) hr (by omega) hu ho hx hy
  rw [hr1,pow_one] at hx
  rw [min_eq_left hbd',Nat.sub_eq_zero_of_le (by omega : u≤t),Nat.add_zero] at hhalf
  have hp0 := hp.pos
  have hmin : 2^c < 3^t := by
    have hg (l : ℕ) (hl : 2 ≤ l) : 4*l < 3^l := by
      induction l,hl using Nat.le_induction with
      | base => decide
      | succ l hl ih => rw [pow_succ]; omega
    exact hbin.trans_lt ((Nat.mul_le_mul_left 4 (Nat.sub_le t u)).trans_lt (hg t (by omega)))
  have hh : p^b < 3^t := hhalf.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨R,hR,hR',_,hdiv⟩ := direct_approx (by omega) hca hx hy
  refine ⟨hod,?_,R,hR,hR',hdiv⟩
  calc
    _ ≤ 2^a*p^b := by omega
    _ = (2^c*p^b)*2^(a-c) := by
      rw [mul_right_comm, ←pow_add,show c+(a-c)=a by omega]
    _ < (3^t*3^t)*2^(a-c) :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt hmin hh) (by positivity)
    _ = _ := by rw [←pow_add,two_mul]

/-- Passing from 2^s to 4^(s/2) loses at most one binary digit. -/
private theorem varLog79 {p q s d t u : ℕ}
    (hp : 0 < p) (ht : 300 ≤ t) (hu : 3 ≤ u)
    (hq : q < 3^(2*t)*2^s) (hy : p^d < 3^t*q^u)
    (hL : 1000*(u:ℝ)*t ≤ (d:ℝ)*log p) :
    0.99*((d:ℝ)*log p) ≤ ((s/2:ℕ):ℝ)*log 4*(u:ℝ) := by
  have ht' : (300:ℝ) ≤ t := by exact_mod_cast ht
  have hu' : (3:ℝ) ≤ u := by exact_mod_cast hu
  have hh : p^d < 3^t*(3^(2*t)*2^s)^u :=
    hy.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq.le _))
  have hl := log_lt_log (by positivity : 0 < (p:ℝ)^d)
    (by exact_mod_cast hh : (p:ℝ)^d < 3^t*(3^(2*t)*2^s)^u)
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hl
  push_cast at hl
  have h2 : (s:ℝ) ≤ 2*↑(s/2:ℕ)+1 := by exact_mod_cast (show s ≤ 2*(s/2)+1 by omega)
  rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
  push_cast
  linarith only [hl,hL,ht',hu',mul_le_mul_of_nonneg_left h2
    (show 0 ≤ (u:ℝ)*log 2 by positivity),
    mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) u),
    mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg (α:=ℝ) t),
    mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α:=ℝ) u),
    mul_le_mul_of_nonneg_left logThree.2 (Nat.cast_nonneg (α:=ℝ) t),
    mul_le_mul_of_nonneg_left logThree.2 (show 0 ≤ (u:ℝ)*t by positivity)]

/-- Binary bound valid for the majorant max(t,300) even at small t. -/
theorem variableRaw89 {p q a b c d t₀ u r T : ℕ}
    (h : (p,q,a,b,c,d,t₀,u,r) ∈ Family850)
    (hca : c<a) (ht0 : t₀ ≤ T) (ht300 : 300 ≤ T) (hlog : 1 ≤ Real.log p) :
    (d:ℝ) < 25*(max 29 (Real.log ((d:ℝ)*Real.log p)))^2 * (u:ℝ)*T := by
  obtain ⟨hodd,hq0,R,hr,hr0,hd⟩ := varParameters79 h hca
  have ht := ht300
  have hq' := hq0.trans_le (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.mul_le_mul_left 2 ht0)))
  have hr' := hr0.trans_le (Nat.pow_le_pow_right (by decide : 0 < 3) ht0)
  rcases h with ⟨hp,_,h5,_,_,_,_,_,hd5,_,hu,_,_,_,hy⟩
  let L := (d:ℝ)*log p
  let F := exp (max 29 (log L))
  have hp0 := hp.pos
  have ht' : (300:ℝ) ≤ T := by exact_mod_cast ht
  have hu' : (3:ℝ) ≤ u := by exact_mod_cast hu
  have hl : 1 ≤ L := by
    unfold L
    linarith only [show (5:ℝ) ≤ d by exact_mod_cast hd5,
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) d)]
  have heF : log F = max 29 (log L) := Real.log_exp _
  have hF : 29 ≤ log F := by rw [heF]; exact le_max_left _ _
  have hLF : L ≤ F := by
    apply (Real.log_le_log_iff (by linarith only [hl]) (Real.exp_pos _)).mp
    rw [heF]
    exact le_max_right _ _
  by_contra! hbad
  change 25*(max 29 (log L))^2*(u:ℝ)*T ≤ d at hbad
  rw [←heF] at hbad
  have hd' : 21000*(u:ℝ)*T ≤ d := by
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 29) hF 2
    have hh : 0 ≤ (u:ℝ)*T := by positivity
    linarith only [hbad,mul_le_mul_of_nonneg_right H hh,hh]
  have htd : T ≤ d := by
    have H : (T:ℝ) ≤ d := by
      linarith only [ht',hd',mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg (α:=ℝ) T)]
    exact_mod_cast H
  have hL : 1000*(u:ℝ)*T ≤ L := by
    unfold L
    linarith only [hd',mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) d),
      show 0 ≤ (u:ℝ)*T by positivity]
  have hy' : p^d < 3^T*q^u := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 3) ht0))
    rw [←hy]
    exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_left (p^d) (by positivity : 0 < (2:ℕ)^c))
  have hs := varLog79 hp0 ht hu hq' hy' hL
  have hR : R < p^d := hr'.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 3) htd).trans
    (Nat.pow_le_pow_left (by omega) d))
  obtain ⟨U,V,hu',hv',hUmod,hi⟩ := signs hp h5 hodd hd hR
  have hU : 1 < |U| := by rw [hu']; exact_mod_cast hp.one_lt
  have hV : 0 < |V| := by rw [hv']; exact_mod_cast hr
  have hv : |(V:ℝ)| = (R:ℝ) := by exact_mod_cast hv'
  have hu'' : |(U:ℝ)| = (p:ℝ) := by exact_mod_cast hu'
  have he : L = (d:ℝ)*log |(U:ℝ)| := by rw [hu'']
  have hvc : log |(V:ℝ)| ≤ 1.1*T := by
    rw [hv]
    have hh := log_lt_log (by positivity : 0 < (R:ℝ))
      (by exact_mod_cast hr' : (R:ℝ) < 3^T)
    rw [log_pow] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left logThree.2 (Nat.cast_nonneg (α:=ℝ) T)]
  have hA : log 4 ≤ log |(U:ℝ)| := by
    rw [hu'']
    exact log_le_log (by norm_num) (by exact_mod_cast (show 4 ≤ p by omega))
  apply noBoxVar79 logFour.1 logFour.2 hU hV hUmod hi ht' hA hvc he _ hs
    (by exact_mod_cast (show 0 < u by omega)) hLF (hl.trans hLF) hF
  · rw [hu'']
    have hh := mul_le_mul_of_nonneg_right hbad (show (0:ℝ) ≤ log p by linarith only [hlog])
    change 25*(log F)^2*(u:ℝ)*T*log p ≤ L at hh
    linarith only [hh]
  · have hh : 4^((a-c)/2) ≤ p^d := by
      have hh' := Nat.le_of_dvd (show 0 < p^d-R by omega) hd
      rw [show (4:ℕ)=2^2 by decide, ←pow_mul]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2*((a-c)/2)≤a-c)).trans
        (hh'.trans (Nat.sub_le _ _))
    have hh' := log_le_log (by positivity : 0 < (4:ℝ)^((a-c)/2))
      (by exact_mod_cast hh : (4:ℝ)^((a-c)/2) ≤ p^d)
    rw [log_pow,log_pow] at hh'
    exact hh'

end Stage89

#print axioms Stage89.variableRaw89
