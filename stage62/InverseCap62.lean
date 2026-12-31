import PrimeMatveev62
namespace Stage62
open Real
set_option maxHeartbeats 0

/-- The gap estimate works for either orientation. -/
theorem powGap62 (x : ℝ) (hx : 1≤x) (u : Nat) (hu : 2≤u) :
    x^u+1 < (x+1)^u := by
  induction u,hu using Nat.le_induction with
  | base => nlinarith
  | succ n hn ih =>
      rw [pow_succ,pow_succ]
      have hxp : 0≤x^n := by positivity
      have h := mul_lt_mul_of_pos_right ih (show 0<x+1 by linarith)
      nlinarith

noncomputable def cap62 (u : ℝ) : ℝ := 700000000000+26200000000*log u

theorem solveLog62 (x u : ℝ) (hx : 0<x) (hu : 1≤u)
    (h : x<1+13100000000*log (10*u*(x+1000))) : x<cap62 u := by
  let z := x+1000
  have hz : 0<z := by unfold z;linarith
  have hC : (0:ℝ)<26200000000 := by norm_num
  have he : (2718/1000:ℝ)<exp 1 := by linarith [Real.exp_one_gt_d9]
  have he27 : exp 27=(exp 1)^27 := by simpa using Real.exp_nat_mul 1 27
  have hlog : log (262000000000:ℝ)<27 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    rw [he27]
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ he (by norm_num) (by decide))
  have hprod : log (10*u*z)=log (262000000000:ℝ)+log u+log (z/26200000000) := by
    rw [←Real.log_mul (show (262000000000:ℝ)≠0 by norm_num) (by positivity : u≠0),
      ←Real.log_mul (by positivity : (262000000000:ℝ)*u≠0) (by positivity : z/26200000000≠0)]
    congr 1
    ring
  have H := Real.log_le_sub_one_of_pos (show 0<z/26200000000 by positivity)
  change x<1+13100000000*log (10*u*z) at h
  rw [hprod] at h
  unfold cap62
  dsimp [z] at H
  linarith only [h,hlog,H]

/-- Smaller constant for the immediate exponents 3, 5, ..., 15. -/
theorem solveSmallLog62 (x u : ℝ) (hx : 0<x) (hu : 1≤u) (hu15 : u≤15)
    (h : x<1+13100000000*log (10*u*(x+1000))) :
    x<420000000000 := by
  by_contra! hbig
  let C : ℝ := 420000001000
  have hC : 0<C := by norm_num [C]
  have hdiv : 0<(x+1000)/C := by positivity
  have he : (2718/1000:ℝ)<exp 1 := by linarith [Real.exp_one_gt_d9]
  have he32 : exp 32=(exp 1)^32 := by simpa using Real.exp_nat_mul 1 32
  have hlog : log (150*C)<32 := by
    apply (Real.log_lt_iff_lt_exp (by positivity)).mpr
    rw [he32]
    exact lt_trans (by norm_num [C]) (pow_lt_pow_left₀ he (by norm_num) (by decide))
  have harg : 10*u*(x+1000)≤150*(x+1000) := by
    nlinarith only [mul_le_mul_of_nonneg_right hu15 (show 0≤x+1000 by positivity)]
  have hle := log_le_log (show 0<10*u*(x+1000) by positivity) harg
  have hid : log (150*(x+1000))=log (150*C)+log ((x+1000)/C) := by
    rw [←Real.log_mul (by positivity : 150*C≠0) (ne_of_gt hdiv)]
    congr 1
    field_simp
  have ht := log_le_sub_one_of_pos hdiv
  rw [hid] at hle
  have hb : log (10*u*(x+1000)) < 32+(x+1000)/C-1 := by
    calc
      _ ≤ log (150*C)+log ((x+1000)/C) := hle
      _ < 32+((x+1000)/C-1) := add_lt_add_of_lt_of_le hlog ht
      _ = _ := by ring
  have hh := h.trans (add_lt_add_left (mul_lt_mul_of_pos_left hb (by norm_num : (0:ℝ)<13100000000)) 1)
  dsimp [C] at hh
  linarith only [hh,hbig]

/-- Input facts are the already established strip and orientation constraints,
    plus the orientation-free ternary dichotomy and half-shift inequality.
    Matveev's published theorem is an explicit hypothesis. -/
theorem inverseCap62 (p q a b c d t u : Nat) (hp : p.Prime)
    (hpmin : 100000000<p) (hb : 6≤b) (hca : c<a)
    (hbd : (u+2)*b<d) (hu : 3≤u) (htu : 2*u<t) (ht : t<2*p)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u)
    (hhalf : p^(2*b)≤3^(t-u))
    (htern : 3^t<p^1000 ∨ 3^(33*t)<q^u)
    (hm : MatveevQThree62) :
    let ell := (a:ℝ)*log 2/log p+b
    ell<cap62 u ∧ (b:ℝ)≤ell ∧
    (u≤15 → ell<420000000000) ∧
    (d:ℝ)<2*(u:ℝ)*(cap62 u+1000) ∧
    (b<500 ∨ 66*(b:ℝ)<(u:ℝ)*ell) := by
  dsimp only
  let X : ℝ := 2^a*(p:ℝ)^b
  let Y : ℝ := 2^c*(p:ℝ)^d
  let T := t-u
  let e := a*u-c
  let M := d-b*u
  let L : ℝ := log Y-log (3^T*X^u)
  let ell : ℝ := (a:ℝ)*log 2/log p+b
  change ell<cap62 u ∧ (b:ℝ)≤ell ∧ _ ∧ _ ∧ _
  have hpR : (100000000:ℝ)<p := by exact_mod_cast hpmin
  have hpl := log_pos (by linarith : (1:ℝ)<p)
  have hX : 0<X := by unfold X; positivity
  have hY : 0<Y := by unfold Y; positivity
  have hX1 : 1≤X := by
    unfold X
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith))
  have hq : (0:ℝ)<q := by
    have H : X+1=3*(q:ℝ) := by unfold X; exact_mod_cast hx
    linarith
  have hqX : (q:ℝ)≤X := by
    have H : X+1=3*(q:ℝ) := by unfold X; exact_mod_cast hx
    linarith
  have hEq : 3^T*(X+1)^u=Y+1 := by
    have hN : 3^(t-u)*(2^a*p^b+1)^u=2^c*p^d+1 := by
      rw [hx,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel (by omega : u≤t),hy]
    unfold T X Y
    exact_mod_cast hN
  have hG := powGap62 X hX1 u (by omega)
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
  have hbell : (b:ℝ)≤ell := by
    unfold ell
    have H := log_pos (by norm_num : (1:ℝ)<2)
    exact le_add_of_nonneg_left (by positivity)
  have hbR : (6:ℝ)≤b := by exact_mod_cast hb
  have hell : 0<ell := by linarith
  have hUL : L<(u:ℝ)/X := by
    have hYupper : Y<3^T*(X+1)^u := by rw [hEq];linarith
    have H := log_lt_log hY hYupper
    rw [Real.log_mul (show (3:ℝ)^T≠0 by positivity) (show (X+1)^u≠0 by positivity),Real.log_pow (X+1)] at H
    have hbase : log (3^T*X^u)=log (3^T)+(u:ℝ)*log X := by
      rw [Real.log_mul (show (3:ℝ)^T≠0 by positivity) (show X^u≠0 by positivity),Real.log_pow X]
    have hlog := Real.log_le_sub_one_of_pos (show 0<(X+1)/X by positivity)
    rw [Real.log_div (by positivity) (ne_of_gt hX)] at hlog
    have heq : (X+1)/X-1=1/X := by field_simp <;> ring
    rw [heq] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (show (0:ℝ)≤u by positivity)
    unfold L
    rw [hbase]
    calc
      _ < (u:ℝ)*(log (X+1)-log X) := by linarith only [H]
      _ ≤ (u:ℝ)*(1/X) := hmul
      _ = (u:ℝ)/X := by ring
  have hupper : log L<(1-ell)*log p := by
    have H := log_lt_log hLp hUL
    rw [Real.log_div (by positivity) (ne_of_gt hX),←helleq] at H
    have hU : (u:ℝ)<p := by exact_mod_cast (show u<p by omega)
    have huL := log_lt_log (show (0:ℝ)<u by exact_mod_cast (show 0<u by omega)) hU
    linarith only [H,huL]
  have hnonE : 0≤(e:ℝ)*log 2 := by positivity
  have hnonT : 0≤(T:ℝ)*log 3 := by positivity
  have heBound : (e:ℝ)*log 2≤(M:ℝ)*log p := by linarith only [hlin,hLp,hnonT]
  have htBound : (T:ℝ)*log 3≤(M:ℝ)*log p := by linarith only [hlin,hLp,hnonE]
  have hlow := inverseMatveev62 hm p e T M hp (by omega) hM heBound htBound (by rw [←hlin];exact hLp)
  rw [←hlin] at hlow
  have hineq : ell<1+13100000000*log (5*(M:ℝ)) := by
    have H : (ell-1)*log p < (13100000000*log (5*(M:ℝ)))*log p := by
      linarith only [hlow,hupper]
    have H' := (mul_lt_mul_right hpl).mp H
    linarith
  have hqlog : log q≤ell*log p := by rw [helleq]; exact log_le_log hq hqX
  have hYlog : log Y=(c:ℝ)*log 2+(d:ℝ)*log p := by
    unfold Y; rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  have hYup : (d:ℝ)*log p<(t:ℝ)*log 3+(u:ℝ)*log q := by
    have H : Y<3^t*(q:ℝ)^u := by
      have H' : Y+1=3^t*(q:ℝ)^u := by unfold Y;exact_mod_cast hy
      linarith
    have HH := log_lt_log hY H
    rw [hYlog,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at HH
    linarith only [HH,show 0≤(c:ℝ)*log 2 by positivity]
  have huR : (3:ℝ)≤u := by exact_mod_cast hu
  have hULd : (d:ℝ)<2*(u:ℝ)*(ell+1000) := by
    apply (mul_lt_mul_right hpl).mp
    have hqu := mul_le_mul_of_nonneg_left hqlog (show (0:ℝ)≤u by positivity)
    rcases htern with hsmall|hlarge
    · have H := log_lt_log (show (0:ℝ)<3^t by positivity)
          (show (3:ℝ)^t<(p:ℝ)^1000 by exact_mod_cast hsmall)
      rw [Real.log_pow,Real.log_pow] at H
      push_cast at H
      nlinarith only [H,hYup,hqu,mul_nonneg (show 0≤(u:ℝ)*ell by positivity) hpl.le,
        mul_nonneg (show 0≤(2*(u:ℝ)-1)*1000 by linarith) hpl.le]
    · have H := log_lt_log (show (0:ℝ)<3^(33*t) by positivity)
          (show (3:ℝ)^(33*t)<(q:ℝ)^u by exact_mod_cast hlarge)
      rw [Real.log_pow,Real.log_pow] at H
      push_cast at H
      nlinarith only [H,hYup,hqu,mul_nonneg (show 0≤(u:ℝ)*ell by positivity) hpl.le,
        mul_pos (show 0<(u:ℝ) by positivity) hpl]
  have hMd : (M:ℝ)≤d := by exact_mod_cast (Nat.sub_le d (b*u))
  have Harg : 5*(M:ℝ)<10*(u:ℝ)*(ell+1000) := by linarith only [hULd,hMd]
  have Hlog := log_lt_log (show 0<5*(M:ℝ) by positivity) Harg
  have hellcap := solveLog62 ell u hell (by linarith) (by linarith only [hineq,Hlog])
  refine ⟨hellcap,hbell, (fun hu15 => solveSmallLog62 ell u hell (by linarith) (by exact_mod_cast hu15) (by linarith only [hineq,Hlog])), hULd.trans (by nlinarith only [mul_lt_mul_of_pos_left hellcap (show 0<2*(u:ℝ) by positivity)]),?_⟩
  rcases htern with hsmall|hlarge
  · left
    have H : p^(2*b)<p^1000 := (hhalf.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le t u))).trans_lt hsmall
    have Hb := (Nat.pow_lt_pow_iff_right hp.one_lt).mp H
    omega
  · right
    have H := log_le_log (show (0:ℝ)<(p:ℝ)^(2*b) by positivity)
        (show (p:ℝ)^(2*b)≤(3:ℝ)^(t-u) by exact_mod_cast hhalf)
    rw [Real.log_pow,Real.log_pow] at H
    push_cast at H
    have H' := log_lt_log (show (0:ℝ)<3^(33*t) by positivity)
        (show (3:ℝ)^(33*t)<(q:ℝ)^u by exact_mod_cast hlarge)
    rw [Real.log_pow,Real.log_pow] at H'
    push_cast at H'
    have hTt : ((t-u:Nat):ℝ)≤t := by exact_mod_cast Nat.sub_le t u
    have h3p := log_pos (by norm_num : (1:ℝ)<3)
    have Ht := mul_le_mul_of_nonneg_right hTt h3p.le
    have Hq := mul_le_mul_of_nonneg_left hqlog (show (0:ℝ)≤u by positivity)
    have Hcap := mul_lt_mul_of_pos_left hellcap (show (0:ℝ)<u by positivity)
    apply (mul_lt_mul_right hpl).mp
    nlinarith only [H,H',Ht,Hq]

#print axioms Stage62.solveLog62
#print axioms Stage62.inverseCap62
end Stage62
