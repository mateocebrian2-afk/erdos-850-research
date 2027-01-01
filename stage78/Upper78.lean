import PrimeMatveev78
import Growth77

namespace Stage78
open Real Cubic850 Stage77
set_option maxHeartbeats 3000000

/- The logarithmic gap is adapted from stage62/InverseCap62.lean.
   We now derive it directly from Family850, and retain d inside
   the logarithm to solve for d and the height simultaneously. -/
/-- The gap estimate works for either orientation. -/
theorem powGap78 (x : ℝ) (hx : 1≤x) (u : Nat) (hu : 2≤u) :
    x^u+1 < (x+1)^u := by
  induction u,hu using Nat.le_induction with
  | base => nlinarith
  | succ n hn ih =>
      rw [pow_succ,pow_succ]
      have hxp : 0≤x^n := by positivity
      have h := mul_lt_mul_of_pos_right ih (show 0<x+1 by linarith)
      nlinarith


/-- Logarithmic height of X to base p. -/
noncomputable def heightX78 (p a b : ℕ) : ℝ := (a:ℝ)*log 2/log p+b

theorem rawLogarithmicUpper78 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hm : MatveevQThree78) :
    heightX78 p a b < log u / log p+12870800000*log ((407743/100000)*(d:ℝ)) := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  obtain ⟨_,hbd,_⟩ := extremosFuertes21 hp hq h5 h11 ha hc h6 hb hd hr hu ho ht hx hy hca
  obtain ⟨hr1,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc h6 hb (by omega) hr (by omega) hu ho hx hy
  rw [hr1,pow_one] at hx
  let X : ℝ := 2^a*(p:ℝ)^b
  let Y : ℝ := 2^c*(p:ℝ)^d
  let T := t-u
  let e := a*u-c
  let M := d-b*u
  let L : ℝ := log Y-log (3^T*X^u)
  let ell : ℝ := (a:ℝ)*log 2/log p+b
  have hpR : (970000000000000:ℝ)<p := by exact_mod_cast hpmin
  have hpl := log_pos (by linarith : (1:ℝ)<p)
  have hX : 0<X := by unfold X; positivity
  have hY : 0<Y := by unfold Y; positivity
  have hX1 : 1≤X := by
    unfold X
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith))
  have hEq : 3^T*(X+1)^u=Y+1 := by
    have hN : 3^(t-u)*(2^a*p^b+1)^u=2^c*p^d+1 := by
      rw [hx,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel (by omega : u≤t),hy]
    unfold T X Y
    exact_mod_cast hN
  have hG := powGap78 X hX1 u (by omega)
  have h3 : (1:ℝ)≤3^T := one_le_pow₀ (by norm_num)
  have hYlower : 3^T*X^u<Y := by
    have H := mul_lt_mul_of_pos_left hG (by positivity : (0:ℝ)<3^T)
    rw [hEq] at H
    linarith
  have hLp : 0<L := sub_pos.mpr (log_lt_log (by positivity) hYlower)
  have hbu : b*u<d := by
    have H := hbd
    rw [Nat.add_mul,mul_comm u b] at H
    omega
  have hca' : c≤a*u := hca.le.trans (Nat.le_mul_of_pos_right a (by omega))
  have hM : 0<M := by unfold M;omega
  have hlin : L=(M:ℝ)*log p-(e:ℝ)*log 2-(T:ℝ)*log 3 := by
    unfold L X Y M e
    simp only [Real.log_mul (show (2:ℝ)^c≠0 by positivity) (show (p:ℝ)^d≠0 by positivity),
      Real.log_mul (show (3:ℝ)^T≠0 by positivity) (show ((2:ℝ)^a*(p:ℝ)^b)^u≠0 by positivity),
      Real.log_pow,Real.log_mul (show (2:ℝ)^a≠0 by positivity) (show (p:ℝ)^b≠0 by positivity),
      Nat.cast_sub hca',Nat.cast_sub hbu.le,Nat.cast_mul]
    ring
  have hXlog : log X=(a:ℝ)*log 2+(b:ℝ)*log p := by
    unfold X;rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  have helleq : ell*log p=log X := by
    rw [hXlog]
    unfold ell
    field_simp
  have hUL : L<(u:ℝ)/X := by
    have hYupper : Y<3^T*(X+1)^u := by rw [hEq];linarith
    have H := log_lt_log hY hYupper
    rw [Real.log_mul (show (3:ℝ)^T≠0 by positivity) (show (X+1)^u≠0 by positivity),Real.log_pow (X+1)] at H
    have hbase : log (3^T*X^u)=log (3^T)+(u:ℝ)*log X := by
      rw [Real.log_mul (show (3:ℝ)^T≠0 by positivity) (show X^u≠0 by positivity),Real.log_pow X]
    have hlog := Real.log_le_sub_one_of_pos (show 0<(X+1)/X by positivity)
    rw [Real.log_div (by positivity) (ne_of_gt hX)] at hlog
    have heq : (X+1)/X-1=1/X := by field_simp; ring
    rw [heq] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (show (0:ℝ)≤u by positivity)
    unfold L
    rw [hbase]
    calc
      _ < (u:ℝ)*(log (X+1)-log X) := by linarith only [H]
      _ ≤ (u:ℝ)*(1/X) := hmul
      _ = (u:ℝ)/X := by ring
  have hupper : log L<(log u / log p-ell)*log p := by
    have H := log_lt_log hLp hUL
    rw [Real.log_div (by positivity) (ne_of_gt hX),←helleq] at H
    rw [sub_mul,div_mul_cancel₀ _ hpl.ne']
    exact H
  have hnonE : 0≤(e:ℝ)*log 2 := by positivity
  have hnonT : 0≤(T:ℝ)*log 3 := by positivity
  have heBound : (e:ℝ)*log 2≤(M:ℝ)*log p := by linarith only [hlin,hLp,hnonT]
  have htBound : (T:ℝ)*log 3≤(M:ℝ)*log p := by linarith only [hlin,hLp,hnonE]
  have hlow := inverseMatveev78 hm p e T M hp (by omega) hM heBound htBound (by rw [←hlin];exact hLp)
  rw [←hlin] at hlow
  have hineq : ell<log u / log p+12870800000*log ((407743/100000)*(M:ℝ)) := by
    have H : (ell-log u / log p)*log p < (12870800000*log ((407743/100000)*(M:ℝ)))*log p := by
      linarith only [hlow,hupper]
    have H' := (mul_lt_mul_iff_left₀ hpl).mp H
    linarith

  have hMd : (M:ℝ)≤d := by exact_mod_cast (Nat.sub_le d (b*u))
  have hlog := log_le_log (by positivity : 0<(407743/100000)*(M:ℝ))
    (mul_le_mul_of_nonneg_left hMd (by norm_num))
  change ell < _
  linarith only [hineq,hlog]

theorem logarithmicUpper78 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hup : u<p) (hm : MatveevQThree78) :
    heightX78 p a b < 1+12870800000*log ((407743/100000)*(d:ℝ)) := by
  have H := rawLogarithmicUpper78 h hpmin hca hm
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hu,_⟩ := h
  have hpl := log_pos (by exact_mod_cast (show 1<p by omega) : (1:ℝ)<p)
  have huL := log_lt_log (show (0:ℝ)<u by exact_mod_cast (show 0<u by omega))
    (show (u:ℝ)<p by exact_mod_cast hup)
  have hlt : log u/log p < 1 := (div_lt_one hpl).mpr huL
  linarith only [H,hlt]

/-- The ternary determinant makes the additive cost of w small.
    This estimate is independent of Matveev and has no upper bound on u. -/
theorem degreeByHeight78 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) :
    (d:ℝ) < 10000 + (1+1/1000000000)*((u:ℝ)*heightX78 p a b) := by
  obtain ⟨w,_,htw,he,hl,hy,hq⟩ := window77 h hpmin hca
  have hp1 : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
  have hpl := log_pos hp1
  have hX : (u:ℝ)*heightX78 p a b*log p = ((a:ℝ)*u)*log 2+((b:ℝ)*u)*log p := by
    unfold heightX78
    field_simp
  have hX0 : 0≤(u:ℝ)*heightX78 p a b := by unfold heightX78; positivity
  have hbound : (d:ℝ) < w + (u:ℝ)*heightX78 p a b := by
    apply (mul_lt_mul_iff_left₀ hpl).mp
    linarith only [hX,hy,hq,show 0≤(c:ℝ)*log 2 by positivity]
  rcases le_total w 10000 with hs|hs
  · linarith only [hs,hbound,hX0]
  have hw84 : 84≤w := by linarith only [hs]
  obtain ⟨L,hL,hP⟩ := planAbove77 t w hw84 htw
  have H := noPlan77 h (by linarith only [hs]) he hl ((multiplierMin77 hw84).trans hL) hP
  rw [mul_assoc, ←he] at H
  rw [multiplier77,if_pos (show 780≤w by linarith only [hs])] at hL
  have hL' : 1+1000000000 ≤ L := by
    have hs2 : (10000:ℝ)^2 ≤ w^2 := pow_le_pow_left₀ (by norm_num) hs _
    linarith only [hs2,hL]
  have hwl : 1000000000*w < (u:ℝ)*heightX78 p a b := by
    apply (mul_lt_mul_iff_left₀ hpl).mp
    have hpos : 0 ≤ w := by linarith only [hs]
    linarith only [mul_le_mul_of_nonneg_right hL' (mul_nonneg hpos hpl.le),H,hy,hq,hX]
  linarith only [hwl,hbound]

/-- A rational certificate for log(4.07743 * 5950200000000) < 30.82. -/
theorem logAnchor78 : log ((407743/100000:ℝ)*5950200000000) < 3082/100 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
  rw [show (3082/100:ℝ)=30+82/100 by norm_num,Real.exp_add]
  have he : (27182818/10000000:ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
  have he30 : exp 30=(exp 1)^30 := by simp
  rw [he30]
  have h30 := pow_lt_pow_left₀ he (by norm_num) (by decide : (30:ℕ)≠0)
  have h82 := Real.sum_le_exp_of_nonneg (show (0:ℝ)≤82/100 by norm_num) 7
  have h82' : (22704/10000:ℝ) ≤ exp (82/100) := by
    apply le_trans _ h82
    norm_num [Finset.sum_range_succ, Nat.factorial]
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right h30 (exp_pos _))
  apply le_trans _ (mul_le_mul_of_nonneg_left h82' (by norm_num))
  norm_num

/-- Solve the scalar inequality for the degree by the tangent at the target. -/
theorem solveUpper78 {x : ℝ} (hx : 0<x)
    (h : x < 10000 + (1+1/1000000000)*(15*(1+12870800000*log ((407743/100000)*x)))) :
    x < 5950200000000 := by
  have hdiv : 0<x/5950200000000 := by positivity
  have hh := log_le_sub_one_of_pos hdiv
  have hlog : log ((407743/100000)*x) =
      log ((407743/100000:ℝ)*5950200000000) + log (x/5950200000000) := by
    rw [← Real.log_mul (by norm_num) hdiv.ne']
    congr 1
    ring
  linarith only [h,hh,hlog,logAnchor78]

theorem upper78 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hu15 : u≤15) (hm : MatveevQThree78) : d < 5950200000000 := by
  have h₁ := logarithmicUpper78 h hpmin hca (by omega) hm
  have h₂ := degreeByHeight78 h hpmin hca
  have hd : 5 ≤ d := by
    obtain ⟨_,_,_,_,_,_,_,_,hd,_⟩ := h
    exact hd
  have hd' : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have h₃ : (u:ℝ)*heightX78 p a b ≤ 15*heightX78 p a b := by
    have hp1 : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
    have hpl := log_pos hp1
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu15) (by unfold heightX78; positivity)
  have H := solveUpper78 hd' (by linarith only [h₁,h₂,h₃])
  exact_mod_cast H

theorem heightUpper78 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hu15 : u≤15) (hm : MatveevQThree78) : heightX78 p a b < 396679000000 := by
  have h₁ := logarithmicUpper78 h hpmin hca (by omega) hm
  have h₂ : (d:ℝ) < 5950200000000 := by exact_mod_cast upper78 h hpmin hca hu15 hm
  have hd : 5 ≤ d := by
    obtain ⟨_,_,_,_,_,_,_,_,hd,_⟩ := h
    exact hd
  have hd' : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hl := log_lt_log (by positivity : 0<(407743/100000)*(d:ℝ))
    (mul_lt_mul_of_pos_left h₂ (by norm_num))
  linarith only [h₁,hl,logAnchor78]

theorem degreeUpper78 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a)
    (hu15 : u≤15) (hm : MatveevQThree78) : d < 396680000000*u := by
  have h₁ := heightUpper78 h hpmin hca hu15 hm
  have h₂ := degreeByHeight78 h hpmin hca
  have hu : 3 ≤ u := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hu,_⟩ := h
    exact hu
  have hu' : (3:ℝ)≤u := by exact_mod_cast hu
  have h₃ := mul_lt_mul_of_pos_left h₁ (by linarith only [hu'] : 0<(u:ℝ))
  have H : (d:ℝ) < 396680000000*u := by linarith only [h₂,h₃,hu']
  exact_mod_cast H

end Stage78
#print axioms Stage78.rawLogarithmicUpper78
#print axioms Stage78.logarithmicUpper78
#print axioms Stage78.degreeByHeight78
#print axioms Stage78.upper78
#print axioms Stage78.heightUpper78
#print axioms Stage78.degreeUpper78

