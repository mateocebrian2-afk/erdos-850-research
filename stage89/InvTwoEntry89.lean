import InvBase89
import Close86
import InvBases89

namespace Stage89
/- Use N=4J ≤ 1001000000000 h^4 P to bound the univariate Taylor error. Adapted from TwoEntry86. -/
open Real Stage85 Stage86
set_option maxHeartbeats 2300000

section
open Stage86
open Real Stage85
set_option maxHeartbeats 1600000
variable {p d M E T h H W R V K N J : ℕ}

noncomputable def invLambda89 (B : InvBases89 p M E T H) : ℝ := log B.yn-log B.yd

noncomputable def invCenter89 (B : InvBases89 p M E T H) (R V : ℕ) : ℝ :=
  if 0 ≤ invLambda89 B then 0 else (R:ℝ)+B.c*V*log p

private theorem unitPos86 {n : ℕ} (hn : (n:ZMod p)≠0) : 0<(n:ℝ) := by
  have hn' : 0<n := Nat.pos_of_ne_zero (fun he => hn (by rw [he];simp))
  exact_mod_cast hn'

private theorem unitLog86 {n : ℕ} (hn : (n:ZMod p)≠0) : 0≤log n := by
  have hn' : 0<n := Nat.pos_of_ne_zero (fun he => hn (by rw [he];simp))
  exact Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))

private theorem whr86 (P : TwoParams86 p d M h H W R V K N J) :
    200*(W:ℝ)*H*R=4*J := by
  have he := P.hj
  rw [P.hn,P.hk] at he
  exact_mod_cast (show 200*W*H*R=4*J by rw [he];ring)

private theorem centered86 {z A b L : ℝ} (hz : 0≤z) (ha : z≤A) (hb : |L|≤b) :
    let t := if 0≤L then 0 else A
    L*t≤0 ∧ 0≤L*(z-t) ∧ L*(z-t) ≤ b*A := by
  have hb' := abs_nonneg L |>.trans hb
  have ha' := hz.trans ha
  dsimp only
  split_ifs with h
  · rw [mul_zero,sub_zero]
    exact ⟨le_rfl,mul_nonneg h hz,mul_le_mul ((le_abs_self L).trans hb) ha hz hb'⟩
  · have h' := le_of_not_ge h
    rw [abs_of_nonpos h'] at hb
    refine ⟨mul_nonpos_of_nonpos_of_nonneg h' ha',mul_nonneg_of_nonpos_of_nonpos h'
      (sub_nonpos.mpr ha),?_⟩
    rw [show L*(z-A)=(-L)*(A-z) by ring]
    exact mul_le_mul hb (by linarith only [hz]) (sub_nonneg.mpr ha) hb'

private theorem xTwo86 (G : Narrow89 p d M E T)
    (P : TwoParams86 p d M h H W R V K N J) (B : InvBases89 p M E T H)
    {r v l : ℕ} (hr : r<R) (hv : v<V) (hl : l<W) :
    let n := M*r+B.S*v
    let x := (l:ℝ)*invLambda89 B*((n:ℝ)/M-invCenter89 B R V)
    (l:ℝ)*invLambda89 B*invCenter89 B R V ≤ 0 ∧ 0≤x ∧ x≤0.07*J := by
  intro n x
  have hp : 0<log p := by linarith only [G.hpL]
  have hm : 0<(M:ℝ) := by exact_mod_cast G.hm
  have hc := B.hc
  have hb := B.hb
  have hz : (n:ℝ)/M ≤ (R:ℝ)+B.c*V*log p := by
    unfold n
    push_cast
    rw [div_le_iff₀ hm]
    calc
      _ ≤ (M:ℝ)*R+(B.c*M*log p)*V :=
        add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hr.le) hm.le)
          (mul_le_mul B.hS (by exact_mod_cast hv.le) (by positivity) (by positivity))
      _ = _ := by ring
  have hL : |invLambda89 B|≤B.b*H := by
    unfold invLambda89
    rw [abs_le]
    constructor <;> linarith only [B.sigY, unitLog86 B.hyn, unitLog86 B.hyd]
  obtain ⟨hlc,hx,hx'⟩ := centered86 (by positivity) hz hL
  refine ⟨?_,?_,?_⟩
  · rw [mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hlc
  · unfold x
    rw [mul_assoc]
    exact mul_nonneg (by positivity) hx
  · unfold x
    rw [mul_assoc]
    calc
      _ ≤ (W:ℝ)*(B.b*H*(R+B.c*V*log p)) :=
        mul_le_mul (by exact_mod_cast hl.le) hx' hx (by positivity)
      _ ≤ W*(B.b*H*(R+B.c*(R:ℝ))) := by
        rw [mul_assoc B.c]
        gcongr
        exact P.vpr
      _ = (B.b*(1+B.c))*((W:ℝ)*H*R) := by ring
      _ ≤ 1.81*((W:ℝ)*H*R) := mul_le_mul_of_nonneg_right B.hbc (by positivity)
      _ ≤ _ := by linarith only [whr86 P,Nat.cast_nonneg (α:=ℝ) J]

private theorem denTwo86 (G : Narrow89 p d M E T)
    (P : TwoParams86 p d M h H W R V K N J) (B : InvBases89 p M E T H)
    {r v : ℕ} (hr : r<R) (hv : v<V) :
    ((↑(B.yd^r*B.xd^v):ℝ))^(W-1) ≤ exp (0.077*J) := by
  have hp : 0<log p := by linarith only [G.hpL]
  have ha := B.ha
  have hb := B.hb
  have hxd := unitPos86 B.hxd
  have hyd := unitPos86 B.hyd
  have hdy : log B.yd ≤ B.b*H := by linarith only [unitLog86 B.hyn,B.sigY]
  have hdx : log B.xd ≤ B.a*H*log p := by
    linarith only [unitLog86 B.hxn,B.sigX,mul_nonneg (Nat.cast_nonneg (α:=ℝ) B.j) hp.le]
  push_cast
  rw [←Real.log_le_iff_le_exp (by positivity),Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  calc
    _ ≤ (W:ℝ)*(R*(B.b*H)+V*(B.a*H*log p)) := by
      exact mul_le_mul (by exact_mod_cast Nat.sub_le W 1)
        (add_le_add (mul_le_mul (by exact_mod_cast hr.le) hdy (unitLog86 B.hyd) (by positivity))
          (mul_le_mul (by exact_mod_cast hv.le) hdx (unitLog86 B.hxd) (by positivity)))
        (add_nonneg (mul_nonneg (by positivity) (unitLog86 B.hyd))
          (mul_nonneg (by positivity) (unitLog86 B.hxd))) (by positivity)
    _ = (W:ℝ)*(R*(B.b*H)+V*log p*(B.a*H)) := by ring
    _ ≤ (W:ℝ)*(R*(B.b*H)+R*(B.a*H)) := by gcongr; exact P.vpr
    _ = (B.a+B.b)*((W:ℝ)*H*R) := by ring
    _ ≤ 3.82*((W:ℝ)*H*R) := mul_le_mul_of_nonneg_right B.hab (by positivity)
    _ ≤ _ := by linarith only [whr86 P,Nat.cast_nonneg (α:=ℝ) J]

private theorem splitTwo86 (G : Narrow89 p d M E T)
    (B : InvBases89 p M E T H) (r v l : ℕ) (hl : l<W) (z : ℝ) :
    let n := M*r+B.S*v
    let D := B.yd^r*B.xd^v
    let U := p^(B.j*v)*(B.yn^r*B.xn^v)
    let x := (l:ℝ)*invLambda89 B*((n:ℝ)/M-z)
    let δ := (l:ℝ)*v*B.j*(M*log p-E*log 2-T*log 3)/M
    (U:ℝ)^l*(D:ℝ)^(W-1-l)=(D:ℝ)^(W-1)*exp ((l:ℝ)*invLambda89 B*z)*exp (x+δ) := by
  intro n D U x δ
  have hp := G.hp.pos
  have hm : 0<(M:ℝ) := by exact_mod_cast G.hm
  have hxd := unitPos86 B.hxd
  have hyd := unitPos86 B.hyd
  have hxn := unitPos86 B.hxn
  have hyn := unitPos86 B.hyn
  have hu : 0<(U:ℝ) := by unfold U;push_cast;positivity
  have hd : 0<(D:ℝ) := by unfold D;push_cast;positivity
  have he : log U - log D = invLambda89 B*((n:ℝ)/M)+
      (v:ℝ)*B.j*(M*log p-E*log 2-T*log 3)/M := by
    unfold U D n invLambda89
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow,Nat.cast_mul]
    have hb := B.eq
    field_simp at hb ⊢
    linear_combination (v:ℝ)*hb
  rw [←Real.log_injOn_pos.eq_iff
    (show _ ∈ Set.Ioi (0:ℝ) from mul_pos (pow_pos hu l) (pow_pos hd (W-1-l)))
    (show _ ∈ Set.Ioi (0:ℝ) from mul_pos (mul_pos (pow_pos hd (W-1)) (exp_pos _)) (exp_pos _)),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),log_exp,log_exp,
    Real.log_pow,Real.log_pow,Real.log_pow,Nat.cast_sub (show l≤W-1 by omega)]
  unfold x δ
  linear_combination (l:ℝ)*he

/-- Exact rational entry and the real bounds in the short-relation case. -/
theorem invTwoEntry89 (G : Narrow89 p d M E T) (hh : h=⌈log d⌉₊)
    (P : TwoParams86 p d M h H W R V K N J) (B : InvBases89 p M E T H)
    {r v l i : ℕ} (hr : r<R) (hv : v<V) (hl : l<W) (hi : i<K) :
    let n := M*r+B.S*v
    let D := B.yd^r*B.xd^v
    let U := p^(B.j*v)*(B.yn^r*B.xn^v)
    let x := (l:ℝ)*invLambda89 B*((n:ℝ)/M-invCenter89 B R V)
    let δ := (l:ℝ)*v*B.j*(M*log p-E*log 2-T*log 3)/M
    let b := (D:ℝ)^(W-1)*exp ((l:ℝ)*invLambda89 B*invCenter89 B R V)*(n.choose i:ℝ)
    (n.choose i:ℝ)*(U:ℝ)^l*(D:ℝ)^(W-1-l)=b*exp (x+δ) ∧
    |b| ≤ exp J ∧ (0≤x ∧ x≤0.07*J) ∧ |δ|≤exp (-3*J) := by
  intro n D U x δ b
  have hp : 0<log p := by linarith only [G.hpL]
  have hm : 0<(M:ℝ) := by exact_mod_cast G.hm
  obtain ⟨hlc,hx⟩ := xTwo86 G P B hr hv hl
  refine ⟨?_,?_,hx,?_⟩
  · have hs : (U:ℝ)^l*(D:ℝ)^(W-1-l)=
        (D:ℝ)^(W-1)*exp ((l:ℝ)*invLambda89 B*invCenter89 B R V)*exp (x+δ) :=
      splitTwo86 G B r v l hl _
    unfold b
    rw [mul_assoc,hs]
    ring
  · have hd : 0<(d:ℝ) := by exact_mod_cast G.hd
    have hd2 : 2≤d := by
      exact_mod_cast (show (2:ℝ) ≤ d by linarith only [G.lower,Real.log_le_self hd.le])
    have hS : (B.S:ℝ)≤1.46*M*log p := by
      apply B.hS.trans
      gcongr
      exact B.hc'
    have hxy : 4*(n+0)<d*K := by simpa [n] using P.binom hS hr hv
    have hC : (n.choose i:ℝ) ≤ (d:ℝ)^K := by
      simpa using pairChoose86 hd2 hxy (show i+0≤K by omega)
    have hE : exp ((l:ℝ)*invLambda89 B*invCenter89 B R V) ≤ 1 :=
      Real.exp_le_one_iff.mpr hlc
    have hJ : 5*K*h=4*J := by rw [P.hj,P.hn,P.hw];ring
    have hJ' : (5:ℝ)*K*h=4*J := by exact_mod_cast hJ
    have hK : (K:ℝ)*log d ≤ 0.8*J := by
      have hL : log d ≤ h := by rw [hh];exact Nat.le_ceil _
      linarith only [hJ',mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) K)]
    unfold b
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ exp (0.077*J) * 1 * (d:ℝ)^K :=
        mul_le_mul (mul_le_mul (denTwo86 G P B hr hv) hE (by positivity) (exp_pos _).le)
          hC (by positivity) (by positivity)
      _ ≤ _ := by
        rw [mul_one,show (d:ℝ)^K=exp (K*log d) by rw [exp_nat_mul,exp_log hd],←exp_add]
        exact exp_le_exp.mpr (by linarith only [hK,Nat.cast_nonneg (α:=ℝ) J])
  · have hsmall : (l:ℝ)*v*B.j ≤ M := by
      exact_mod_cast ((Nat.mul_le_mul (Nat.mul_le_mul hl.le hv.le) B.hj').trans P.wvh.le)
    have hg := G.pos
    unfold δ
    rw [abs_of_nonneg (by positivity),div_le_iff₀ hm]
    have hu := G.gap.le.trans (exp_le_exp.mpr (show -2000000000*(⌈log d⌉₊:ℝ)^6*log p ≤ -3*J by
      rw [←hh]
      have hN : 4*(J:ℝ) = N := by exact_mod_cast P.hj
      have hh46 : (46:ℝ) ≤ h := by exact_mod_cast P.hmin
      have hh2 := pow_le_pow_left₀ (by norm_num) hh46 2
      have ht := mul_le_mul_of_nonneg_right hh2 (show 0 ≤ (h:ℝ)^4*log p by positivity)
      linarith only [ht,P.nhi,hN,Nat.cast_nonneg (α:=ℝ) J]))
    rw [mul_comm (exp _)]
    exact mul_le_mul hsmall hu hg.le hm.le

end

end Stage89
