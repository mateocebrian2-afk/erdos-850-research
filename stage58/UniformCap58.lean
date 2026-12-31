import MatveevExternal56
namespace Stage58
open Stage56
set_option maxHeartbeats 0

/-- Uniform tangent cap; the larger weight still fits the original bound. -/
theorem cap18058 (b : ℝ) (hb : 0<b)
    (h : b < 1+13100000000*Real.log (180*b)) : b<420000000000 := by
  by_contra! hbig
  have hd : 0 < b/(420000000000:ℝ) := div_pos hb (by norm_num)
  have he : (2718/1000:ℝ)<Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp : (2718/1000:ℝ)^32<(Real.exp 1)^32 :=
    pow_lt_pow_left₀ he (by norm_num) (by decide)
  have he32 : Real.exp 32=(Real.exp 1)^32 := by simpa using Real.exp_nat_mul 1 32
  have hlog : Real.log (180*420000000000:ℝ)<32 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    rw [he32]
    exact lt_trans (by norm_num) hp
  have heq : Real.log (180*b)=Real.log (180*420000000000:ℝ)+Real.log (b/420000000000) := by
    rw [←Real.log_mul (by norm_num) (ne_of_gt hd)]
    congr 1
    ring
  have hlo := add_lt_add_of_lt_of_le hlog (Real.log_le_sub_one_of_pos hd)
  rw [heq] at h
  have hbound := h.trans (add_lt_add_left (mul_lt_mul_of_pos_left hlo (by norm_num : (0:ℝ)<13100000000)) 1)
  ring_nf at hbound
  linarith only [hbound,hbig]

/-- A weighted parameter of 42*b suffices for the identical 420e9 cap. -/
theorem capFromMatveev58 (p b L : ℝ) (hp : 1<p) (hb : 1≤b) (hL : 0<L)
    (hupper : Real.log L≤(1-b)*Real.log p)
    (hlower : -(matveevK56*Real.log p*Real.log (63*Real.exp 1*b))<Real.log L) :
    b<420000000000 := by
  have hpl := Real.log_pos hp
  have hbpos : 0<b := by linarith
  have he : 63*Real.exp 1<180 := by linarith [Real.exp_one_lt_d9]
  have hloglt : Real.log (63*Real.exp 1*b)<Real.log (180*b) :=
    Real.log_lt_log (by positivity) (mul_lt_mul_of_pos_right he hbpos)
  have hlogpos : 0<Real.log (63*Real.exp 1*b) := by
    apply Real.log_pos
    have he1 : 1<Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    nlinarith
  have hprod := (mul_lt_mul_of_pos_right matveevKUpper56 hlogpos).trans
    (mul_lt_mul_of_pos_left hloglt (by norm_num : (0:ℝ)<13100000000))
  have hbound : -(matveevK56*Real.log (63*Real.exp 1*b))*Real.log p < (1-b)*Real.log p := by
    calc
      _ = -(matveevK56*Real.log p*Real.log (63*Real.exp 1*b)) := by ring
      _ < Real.log L := hlower
      _ ≤ _ := hupper
  have hc := (mul_lt_mul_right hpl).mp hbound
  exact cap18058 b hbpos (by linarith)

/-- For every u≥2 the binomial gap is strict; no case split at u=5,7. -/
theorem powGap58 (x : ℝ) (hx : 1≤x) (u : Nat) (hu : 2≤u) :
    x^u+1 < (x+1)^u := by
  induction u,hu using Nat.le_induction with
  | base => nlinarith
  | succ n hn ih =>
      rw [pow_succ,pow_succ]
      have hxp : 0≤x^n := by positivity
      have h := mul_lt_mul_of_pos_right ih (show 0<x+1 by linarith)
      nlinarith

/-- Uniform analytic result with the original height bound 2^(10*c)<q^313,
    avoiding the later assumption 3^t<q entirely. -/
theorem uniformCap58 (p q a b c d t u : Nat) (hp : p.Prime)
    (hpmin : 100000000<p) (ha : 2≤a) (hb : 6≤b) (hdb : d<b)
    (hu : 2≤u) (htu : u<t) (ht : t<2*p)
    (hdy : 2^(a-2)∣t-u)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u)
    (hheight : 2^(10*c)<q^313) (hm : MatveevQThree56) :
    b<420000000000 ∧ u≤42 := by
  let X : ℝ := 2^a*(p:ℝ)^b
  let Y : ℝ := 2^c*(p:ℝ)^d
  let T := t-u
  let e := c-a*u
  let M := b*u-d
  let L : ℝ := Real.log Y-Real.log (3^T*X^u)
  have hpR : (100000000:ℝ)<p := by exact_mod_cast hpmin
  have hX : 0<X := by unfold X; positivity
  have hY : 0<Y := by unfold Y; positivity
  have hXp : (p:ℝ)≤X := by
    have hpp : (p:ℝ)≤(p:ℝ)^b := by
      simpa using pow_le_pow_right₀ (by linarith : (1:ℝ)≤p) (show 1≤b by omega)
    unfold X
    have h2 : (1:ℝ)≤2^a := one_le_pow₀ (by norm_num)
    nlinarith [show 0≤(p:ℝ)^b by positivity]
  have hq : (0:ℝ)<q := by
    have H : X+1=3*(q:ℝ) := by unfold X;exact_mod_cast hx
    linarith
  have hqX : (q:ℝ)≤X := by
    have H : X+1=3*(q:ℝ) := by unfold X;exact_mod_cast hx
    linarith
  have hEq : 3^T*(X+1)^u=Y+1 := by
    have hN : 3^(t-u)*(2^a*p^b+1)^u=2^c*p^d+1 := by
      rw [hx,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel htu.le,hy]
    unfold T X Y
    exact_mod_cast hN
  have hG := powGap58 X (by linarith) u hu
  have h3 : (1:ℝ)≤3^T := one_le_pow₀ (by norm_num)
  have hYlower : 3^T*X^u<Y := by
    have H := mul_lt_mul_of_pos_left hG (by positivity : (0:ℝ)<3^T)
    rw [hEq] at H
    linarith
  have hLp : 0<L := sub_pos.mpr (Real.log_lt_log (by positivity) hYlower)
  have hM : 0<M := by
    have H := Nat.le_mul_of_pos_right b (show 0<u by omega)
    dsimp [M]; omega
  have hE : a*u≤c := by
    by_contra! h
    have hy' : Y≤X^u := by
      unfold Y X
      rw [mul_pow,←pow_mul,←pow_mul]
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) h.le)
        (pow_le_pow_right₀ (by linarith : (1:ℝ)≤p) (by dsimp [M] at hM;omega)) (by positivity) (by positivity)
    have H : X^u≤3^T*X^u := by nlinarith [show 0≤X^u by positivity]
    exact (not_lt_of_ge (hy'.trans H)) hYlower
  have hlin : L=(e:ℝ)*Real.log 2-(T:ℝ)*Real.log 3-(M:ℝ)*Real.log p := by
    have hMd : d≤b*u := by dsimp [M] at hM;omega
    unfold L X Y e M
    simp only [Real.log_mul (show (2:ℝ)^c≠0 by positivity) (show (p:ℝ)^d≠0 by positivity),
      Real.log_mul (show (3:ℝ)^T≠0 by positivity) (show ((2:ℝ)^a*(p:ℝ)^b)^u≠0 by positivity),
      Real.log_pow,Real.log_mul (show (2:ℝ)^a≠0 by positivity) (show (p:ℝ)^b≠0 by positivity),
      Nat.cast_sub hE,Nat.cast_sub hMd,Nat.cast_mul]
    ring
  have hXlog : Real.log X=(a:ℝ)*Real.log 2+(b:ℝ)*Real.log p := by
    unfold X;rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  have hUL : L<(u:ℝ)/X := by
    have hYupper : Y<3^T*(X+1)^u := by rw [hEq];linarith
    have H := Real.log_lt_log hY hYupper
    rw [Real.log_mul (show (3:ℝ)^T≠0 by positivity) (show (X+1)^u≠0 by positivity),Real.log_pow (X+1)] at H
    have hbase : Real.log (3^T*X^u)=Real.log (3^T)+(u:ℝ)*Real.log X := by
      rw [Real.log_mul (show (3:ℝ)^T≠0 by positivity) (show X^u≠0 by positivity),Real.log_pow X]
    have hlog := Real.log_le_sub_one_of_pos (show 0<(X+1)/X by positivity)
    rw [Real.log_div (by positivity) (ne_of_gt hX)] at hlog
    have heq : (X+1)/X-1=1/X := by field_simp <;> ring
    rw [heq] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (show (0:ℝ)≤u by positivity)
    unfold L
    rw [hbase]
    calc
      _ < (u:ℝ)*(Real.log (X+1)-Real.log X) := by linarith only [H]
      _ ≤ (u:ℝ)*(1/X) := hmul
      _ = (u:ℝ)/X := by ring
  have haP : 2^a≤p^2 := by
    have hD := Nat.le_of_dvd (show 0<t-u by omega) hdy
    have hpow : 2^a=4*2^(a-2) := by
      conv_lhs => rw [show a=(a-2)+2 by omega,pow_add]
      norm_num [mul_comm]
    have hp2 : 8*p≤p^2 := by nlinarith
    rw [hpow];omega
  have hal := Real.log_le_log (show (0:ℝ)<2^a by positivity) (show (2:ℝ)^a≤(p:ℝ)^2 by exact_mod_cast haP)
  rw [Real.log_pow,Real.log_pow] at hal
  have hXb : Real.log X≤((b:ℝ)+2)*Real.log p := by
    rw [hXlog];push_cast at hal; nlinarith
  have hcl := Real.log_lt_log (show (0:ℝ)<2^(10*c) by positivity)
    (show (2:ℝ)^(10*c)<(q:ℝ)^313 by exact_mod_cast hheight)
  rw [Real.log_pow,Real.log_pow] at hcl
  push_cast at hcl
  have hql := Real.log_le_log hq hqX
  have hpl := Real.log_pos (by linarith : (1:ℝ)<p)
  have hbR : (6:ℝ)≤b := by exact_mod_cast hb
  have h42 : (313/10:ℝ)*((b:ℝ)+2)≤42*b := by linarith
  have hcBound : (c:ℝ)*Real.log 2≤42*(b:ℝ)*Real.log p := by
    nlinarith only [hcl,hql,hXb,mul_le_mul_of_nonneg_right h42 hpl.le]
  have heC : (e:ℝ)≤c := by exact_mod_cast (show e≤c by dsimp [e];omega)
  have heBound := (mul_le_mul_of_nonneg_right heC (Real.log_nonneg (by norm_num : (1:ℝ)≤2))).trans hcBound
  have hTBound : (T:ℝ)*Real.log 3≤42*(b:ℝ)*Real.log p := by
    nlinarith only [hlin,hLp,heBound,mul_nonneg (show (0:ℝ)≤M by positivity) hpl.le]
  have hMbound : (M:ℝ)*Real.log p≤42*(b:ℝ)*Real.log p := by
    nlinarith only [hlin,hLp,heBound,
      mul_nonneg (show (0:ℝ)≤T by positivity) (Real.log_nonneg (by norm_num : (1:ℝ)≤3))]
  have hMb : (M:ℝ)≤42*(b:ℝ) := by
    apply (mul_le_mul_right hpl).mp
    exact hMbound
  have hMbN : M≤42*b := by exact_mod_cast hMb
  have hbu : b*u=M+d := by dsimp [M] at *;omega
  have hu42 : u≤42 := by
    by_contra! h
    have H := Nat.mul_le_mul_left b (show 43≤u by omega)
    rw [hbu] at H
    omega
  have hlogU : Real.log L≤(1-(b:ℝ))*Real.log p := by
    have H := Real.log_lt_log hLp hUL
    rw [Real.log_div (by positivity) (ne_of_gt hX),hXlog] at H
    have hU : (u:ℝ)<p := by exact_mod_cast (show u<p by omega)
    have huL := Real.log_lt_log (show (0:ℝ)<u by exact_mod_cast (show 0<u by omega)) hU
    nlinarith [mul_nonneg (show (0:ℝ)≤a by positivity) (Real.log_nonneg (by norm_num : (1:ℝ)≤2))]
  have h := specializeMatveev56 hm p e T M (42*b) hp (by omega) hM (by omega)
    (by push_cast; exact heBound) (by push_cast;exact hTBound) (by push_cast;exact hMbound)
    (by rw [←hlin];exact hLp)
  have heq : 3*Real.exp 1/2*((42*b:Nat):ℝ)=63*Real.exp 1*(b:ℝ) := by push_cast;ring
  rw [heq,←hlin] at h
  exact ⟨by exact_mod_cast capFromMatveev58 p b L (by linarith) (by linarith) hLp hlogU h,hu42⟩

theorem normalizedCap58 (b d : Nat) (hb : b<420000000000) : b / b.gcd d<420000000000 :=
  (Nat.div_le_self _ _).trans_lt hb

#print axioms Stage58.uniformCap58
#print axioms Stage58.normalizedCap58
end Stage58
