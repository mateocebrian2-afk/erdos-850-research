import Curvature103
import Mathlib.Tactic.FieldSimp

/-! Convexity estimates for the three reduced fractions and for their
reciprocals. The reciprocal estimate requires a strict exponent gap. -/
namespace Stage103
set_option maxHeartbeats 2500000

private theorem ratPow103 {a b : ℚ} {r s : ℕ} (ha : 0<a)
    (hab : a<b) (hb : b<1) (hr : 0<r) (hrs : r≤s) :
    0<a^s/b^r ∧ a^s/b^r<1 ∧ 1-a^s/b^r < (s:ℚ)*(1-a) := by
  have hb' := ha.trans hab
  have h1 := pow_lt_pow_left₀ hab ha.le hr.ne'
  have h2 := pow_le_pow_of_le_one ha.le (hab.trans hb).le hrs
  have h3 := pow_lt_one₀ hb'.le hb hr.ne'
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr (h2.trans_lt h1), ?_⟩
  have h4 : a^s < a^s/b^r :=
    (lt_div_iff₀ (by positivity)).mpr (by
      simpa only [mul_one] using mul_lt_mul_of_pos_left h3 (by positivity : 0<a^s))
  have h5 := one_add_mul_le_pow (by linarith : -2≤a-1) s
  rw [show 1+(a-1)=a by ring] at h5
  linarith

private theorem strictReciprocal103 {x y : ℚ} {r s : ℕ}
    (hx : 0<x) (hxy : x<y) (hr : 0<r) (hrs : r<s) :
    2 < (x/(x+1))^s / (y/(y+1))^r + ((y+1)/(y+2))^r / ((x+1)/(x+2))^s := by
  have hy := hx.trans hxy
  let a := x/(x+1)
  let c := (x+2)/(x+1)
  let p := a/(y/(y+1))
  let q := ((y+1)/(y+2))*c
  have ha : 0<a := by unfold a; positivity
  have ha' : a<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hc : 1<c := (one_lt_div (by positivity)).mpr (by linarith)
  have hp : 0<p := by unfold p; positivity
  have hp' : p<1 := (div_lt_one (by positivity)).mpr
    ((div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith))
  have hq : 1<q := by unfold q c; field_simp; nlinarith
  have hsum : a+c=2 := by unfold a c; field_simp; ring
  have hd : a*(1-p)<c*(q-1) := by
    unfold q p c a
    field_simp
    nlinarith [sq_pos_of_pos (sub_pos.mpr hxy)]
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hrs.le
  have ht' : 1≤t := by omega
  have h1 : a^t≤a := by simpa using pow_le_pow_of_le_one ha.le ha'.le ht'
  have h2 : c≤c^t := by simpa using pow_le_pow_right₀ hc.le ht'
  have h3 : a^t*(1-p)<c^t*(q-1) :=
    ((mul_le_mul_of_nonneg_right h1 (by linarith : 0≤1-p)).trans_lt hd).trans_le
      (mul_le_mul_of_nonneg_right h2 (by linarith))
  have hbc (z : ℚ) (hz : 0<z) (k : ℕ) : 1+(k:ℚ)*(z-1) ≤ z^k := by
    simpa only [show 1+(z-1)=z by ring] using one_add_mul_le_pow (by linarith : -2≤z-1) k
  have hc0 : 0<c := by linarith
  have h4 : 2≤a^t+c^t := by
    linarith [hbc a ha t,hbc c hc0 t,congrArg (fun z : ℚ => (t:ℚ)*z) hsum]
  have h5 := mul_le_mul_of_nonneg_left (hbc p hp r) (pow_nonneg ha.le t)
  have h6 := mul_le_mul_of_nonneg_left (hbc q (by linarith) r) (pow_nonneg hc0.le t)
  have h7 := mul_lt_mul_of_pos_left h3 (by exact_mod_cast hr : (0:ℚ)<r)
  have hs : 2<a^t*p^r+c^t*q^r := by linarith
  convert hs using 1
  unfold p q a c
  rw [ht, pow_add, pow_add, div_pow, mul_pow]
  repeat rw [div_pow]
  field_simp

private def step103 (x y : ℚ) (r s : ℕ) :=
  (x/(x+1))^s / (y/(y+1))^r

private theorem stepBound103 {x y : ℚ} {r s : ℕ}
    (hx : 0<x) (hxy : x<y) (hr : 0<r) (hrs : r≤s) :
    0<step103 x y r s ∧ step103 x y r s<1 ∧
    (1-step103 x y r s)*(x+1) < (s:ℚ) := by
  have hy := hx.trans hxy
  obtain ⟨h1,h2,h3⟩ := ratPow103 (by positivity : 0<x/(x+1))
    ((div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith) :
      x/(x+1)<y/(y+1)) ((div_lt_one (by positivity)).mpr (by linarith)) hr hrs
  refine ⟨h1,h2,lt_of_lt_of_eq (mul_lt_mul_of_pos_right h3 (by positivity : 0<x+1)) ?_⟩
  field_simp
  ring

private theorem deltaBound103 {x y : ℚ} {r s : ℕ}
    (hx : 0<x) (hxy : x<y) (hr : 0<r) (hrs : r≤s) :
    let u := step103 x y r s
    let v := step103 (x+1) (y+1) r s
    u<v ∧ (v-u)*(x+1)^2 < (s:ℚ) := by
  have hy := hx.trans hxy
  let a := x*(x+2)/(x+1)^2
  let b := y*(y+2)/(y+1)^2
  have ha : 0<a := by unfold a; positivity
  have hb : b<1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  have he (z : ℚ) (hz : 0<z) : z*(z+2)/(z+1)^2=1-1/(z+1)^2 := by
    field_simp
    ring
  have hab : a<b := by
    unfold a b
    rw [he x hx,he y hy]
    exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) (by nlinarith)) _
  obtain ⟨_,h₂,h₃⟩ := ratPow103 ha hab hb hr hrs
  dsimp only
  have hh : step103 x y r s / step103 (x+1) (y+1) r s = a^s/b^r := by
    unfold a b step103
    simp only [show x+1+1=x+2 by ring, show y+1+1=y+2 by ring, div_pow,mul_pow,←pow_mul]
    rw [mul_comm 2 s,mul_comm 2 r,pow_mul,pow_mul]
    field_simp
  rw [←hh] at h₂ h₃
  obtain ⟨hv,hv',_⟩ := stepBound103 (by positivity : 0<x+1) (by linarith : x+1<y+1) hr hrs
  have hu := (div_lt_one hv).mp h₂
  refine ⟨hu,?_⟩
  unfold a at h₃
  rw [he x hx,sub_sub_cancel,mul_one_div] at h₃
  have ht := (lt_div_iff₀ (by positivity : 0<(x+1)^2)).mp h₃
  have hr' := sub_pos.mpr hu
  rw [one_sub_div hv.ne'] at ht
  have hl := le_div_iff₀ hv |>.mpr (mul_le_of_le_one_right hr'.le hv'.le)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hl (by positivity)) ht

private theorem convexRatio103 {x y : ℚ} {r s : ℕ}
    (hx : 0<x) (hxy : x<y) (hr : 0<r) (hrs : r≤s) :
    let u := step103 x y r s
    let v := step103 (x+1) (y+1) r s
    (0<1-2*u+u*v ∧ (1-2*u+u*v)*(x+1)^2 < (s:ℚ)*(s+1)) ∧
    (r<s → 0<1-2*v+v*u ∧ (1-2*v+v*u)*(x+2)^2 < (s:ℚ)^2) := by
  let u := step103 x y r s
  let v := step103 (x+1) (y+1) r s
  have ⟨hu,hu',hu1⟩ : 0<u ∧ u<1 ∧ (1-u)*(x+1)<s := stepBound103 hx hxy hr hrs
  have ⟨hv,hv',hv1⟩ : 0<v ∧ v<1 ∧ (1-v)*(x+1+1)<s :=
    stepBound103 (by positivity) (by linarith) hr hrs
  have ⟨huv,ht⟩ : u<v ∧ (v-u)*(x+1)^2<s := deltaBound103 hx hxy hr hrs
  have hs : (0:ℚ)<s := by exact_mod_cast (show 0<s by omega)
  have he : 1-2*u+u*v=(1-u)^2+u*(v-u) := by ring
  have hf : 1-2*v+v*u=(1-v)^2-v*(v-u) := by ring
  have hz : 0<v-u := by linarith
  dsimp only
  constructor
  · rw [he]
    refine ⟨by positivity,?_⟩
    have hu2 := pow_lt_pow_left₀ hu1 (by have := sub_pos.mpr hu'; positivity) (by decide : 2≠0)
    rw [mul_pow] at hu2
    have hs' := mul_lt_mul_of_pos_left ht hu
    have huv' := mul_lt_of_lt_one_left hs hu'
    linarith
  intro hi
  constructor
  · have hh : 2 < u + 1/v := by
      have hh := strictReciprocal103 hx hxy hr hi
      unfold u v step103
      rw [one_div, inv_div,show x+1+1=x+2 by ring, show y+1+1=y+2 by ring]
      exact hh
    have hhv := mul_lt_mul_of_pos_left hh hv
    rw [mul_add,mul_one_div_cancel hv.ne'] at hhv
    linarith
  rw [hf]
  rw [show x+1+1=x+2 by ring] at hv1
  have hv2 := pow_lt_pow_left₀ hv1 (by have := sub_pos.mpr hv'; positivity) (by decide : 2≠0)
  rw [mul_pow] at hv2
  rw [sub_mul]
  exact (sub_lt_self _ (by positivity)).trans hv2

private theorem scale103 {u v : ℚ} {A B C H Z : ℕ} (hA : 0<A)
    (hu : A*u=(B:ℚ)) (hv : B*v=(C:ℚ))
    (h : 0<1-2*u+u*v ∧ (1-2*u+u*v)*H < (Z:ℚ)) : H<Z*A := by
  have hA' : (0:ℚ)<A := by exact_mod_cast hA
  have he : (A:ℚ)*(1-2*u+u*v) = A+C-2*B := by
    rw [mul_add,mul_sub,mul_one,mul_left_comm (A:ℚ) 2,←mul_assoc (A:ℚ) u,hu,hv]
    ring
  have hp := mul_pos hA' h.1
  rw [he] at hp
  have hi : 2*B<A+C := by exact_mod_cast (sub_pos.mp hp)
  have hl : (1:ℚ) ≤ A+C-2*B := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 1+2*B ≤ A+C by omega)
  have hm := mul_lt_mul_of_pos_left h.2 hA'
  rw [←mul_assoc,he,mul_comm (A:ℚ) (Z:ℚ)] at hm
  have ht := le_trans (le_refl (H:ℚ)) (le_mul_of_one_le_left (Nat.cast_nonneg _) hl)
  exact_mod_cast ht.trans_lt hm

private theorem stepFromNat103 {x y r s U V W Z : ℕ} (hx : 0<x) (hy : 0<y)
    (h : x^s*U=y^r*V) (k : (x+1)^s*W=(y+1)^r*Z) :
    (U:ℚ)*Z*step103 x y r s = V*W := by
  have h1 : (x:ℚ)^s*U=(y:ℚ)^r*V := by exact_mod_cast h
  have h2 : ((x:ℚ)+1)^s*W=((y:ℚ)+1)^r*Z := by exact_mod_cast k
  unfold step103
  rw [div_pow,div_pow]
  field_simp
  linear_combination ((y:ℚ)+1)^r*Z*h1 - (y:ℚ)^r*V*h2

theorem convex103 {x y r s : ℕ} {U V : ℕ → ℕ} (hx : 0<x) (hxy : x<y)
    (hr : 0<r) (hrs : r≤s) (hu : ∀ i : ℕ, i≤2 → 0<U i)
    (h : ∀ i : ℕ, i≤2 → (x+i)^s*U i=(y+i)^r*V i) :
    (x+1)^2 < (s*(s+1))*(U 0*V 1*V 2) ∧
    (r<s → (x+2)^2 < s^2*(U 0*U 1*V 2)) := by
  have hv (i : ℕ) (hi : i≤2) : 0<V i := by
    apply Nat.pos_of_mul_pos_left (a:=(y+i)^r)
    rw [←h i hi]
    exact Nat.mul_pos (by positivity) (hu i hi)
  have hy : 0<y := by omega
  have h1 := stepFromNat103 hx hy (h 0 (by decide)) (h 1 (by decide))
  have h2 := stepFromNat103 (x:=x+1) (y:=y+1) (by omega) (by omega)
    (h 1 (by decide)) (h 2 (by decide))
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one] at h2
  obtain ⟨hl,hh⟩ := convexRatio103 (x:=(x:ℚ)) (y:=(y:ℚ))
    (by exact_mod_cast hx) (by exact_mod_cast hxy) hr hrs
  have hU₀ := hu 0 (by decide)
  have hU₁ := hu 1 (by decide)
  have hV₁ := hv 1 (by decide)
  have hV₂ := hv 2 (by decide)
  constructor
  · apply scale103 (u:=step103 x y r s) (v:=step103 (x+1) (y+1) r s)
      (B:=V 0*U 1*V 2) (C:=V 0*V 1*U 2) (by positivity)
    · push_cast
      rw [mul_right_comm _ (V 2:ℚ),h1]
    · push_cast
      rw [mul_assoc, mul_assoc,←mul_assoc (U 1:ℚ) (V 2:ℚ),h2,←mul_assoc]
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one] using hl
  intro hi
  apply scale103 (v:=step103 x y r s) (u:=step103 (x+1) (y+1) r s)
    (B:=U 0*V 1*U 2) (C:=V 0*U 1*U 2) (by positivity)
  · push_cast
    rw [mul_assoc,mul_assoc,←mul_assoc (U 1:ℚ) (V 2:ℚ),h2,←mul_assoc]
  · push_cast
    rw [mul_right_comm _ (U 2:ℚ),h1]
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hh hi

end Stage103
