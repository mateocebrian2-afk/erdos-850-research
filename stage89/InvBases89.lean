import InvBase89
import Close86
import InvGrid89

namespace Stage89
/- Adapted from InvBases89, Ratio86, Ratios86 and Short86. Retain the full gcd in the projected estimate. -/
open Real Stage85 Stage86
set_option maxHeartbeats 2300000

section
open Stage86
open Real Stage85
/-- X = p^j * xn / xd and Y = yn / yd. -/
structure InvBases89 (p M E T H : ℕ) where
  S : ℕ
  j : ℕ
  xn : ℕ
  xd : ℕ
  yn : ℕ
  yd : ℕ
  a : ℝ
  b : ℝ
  c : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  hab : a+b ≤ 3.82
  hbc : b*(1+c) ≤ 1.81
  hc' : c ≤ 1.46
  hj : 0<j
  hj' : j≤H
  hg : Nat.gcd M S ≤ Nat.gcd M (Nat.gcd E T)*H
  hS : (S:ℝ) ≤ c*M*log p
  hxn : (xn:ZMod p)≠0
  hxd : (xd:ZMod p)≠0
  hyn : (yn:ZMod p)≠0
  hyd : (yd:ZMod p)≠0
  sigX : (j:ℝ)*log p+log xn+log xd ≤ a*H*log p
  sigY : log yn+log yd ≤ b*H
  eq : (j:ℝ)*log p+log xn-log xd =
    (S:ℝ)/M*(log yn-log yd)+(j:ℝ)*(M*log p-E*log 2-T*log 3)/M

end
section
open Stage86
open Real Stage85
set_option maxHeartbeats 1500000
variable {p d M E T H : ℕ}

theorem invPrime89 (h : Narrow89 p d M E T) : 3<p := by
  have hp := Real.log_le_sub_one_of_pos (show (0:ℝ)<p by exact_mod_cast h.hp.pos)
  exact_mod_cast (show (3:ℝ)<p by linarith only [hp,h.hpL])

private theorem signedLogs86 (a : ℕ) (_ha : 0<a) (k : ℤ) :
    log (↑(a^(-k).toNat):ℝ)-log (↑(a^k.toNat):ℝ) = -(k:ℝ)*log a ∧
    log (↑(a^(-k).toNat):ℝ)+log (↑(a^k.toNat):ℝ) = |(k:ℝ)| *log a := by
  rw [Nat.cast_pow, Nat.cast_pow, log_pow, log_pow]
  rcases le_total 0 k with hk|hk
  · have hh : (0:ℝ)≤k := by exact_mod_cast hk
    have hh' : (k.toNat : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk
    simp [Int.toNat_eq_zero.mpr (neg_nonpos.mpr hk), hh',abs_of_nonneg hh]
  · have hh : (k:ℝ)≤0 := by exact_mod_cast hk
    have hh' : ((-k).toNat : ℝ) = -(k:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (neg_nonneg.mpr hk)
    simp [Int.toNat_eq_zero.mpr hk, hh',abs_of_nonpos hh]

private theorem normalize86 {a b c : ℤ} {U V M : ℕ} (ha : a≠0)
    (he : a*U+b*V=c*M) :
    ∃ B C : ℤ, B.natAbs=b.natAbs ∧
      (a.natAbs:ℝ)*U+(B:ℝ)*V=(C:ℝ)*M := by
  have hh : (a:ℝ)*U+(b:ℝ)*V=(c:ℝ)*M := by exact_mod_cast he
  rw [Int.cast_natAbs, Int.cast_abs]
  rcases lt_or_gt_of_ne ha with h|h
  · refine ⟨-b,-c,by simp,?_⟩
    rw [abs_of_neg (by exact_mod_cast h : (a:ℝ)<0),Int.cast_neg,Int.cast_neg]
    linarith
  · exact ⟨b,c,rfl,by rw [abs_of_pos (by exact_mod_cast h : (0:ℝ)<a)];exact hh⟩

/-- Clear the signed exponents using numerator and denominator separately.
    Reduction to lowest terms is unnecessary because every removed factor
    is already prime to p. -/
theorem invSignedBases89 (h : Narrow89 p d M E T)
    {A B U S : ℕ} (hA : 0<A) (hAp : A<p) (hB : 0<B) (hBp : B<p)
    {α β γ : ℤ} (hα : α≠0) (hα' : α.natAbs≤H) 
    (hr : α*U+β*S=γ*M) (hg : Nat.gcd M S ≤ Nat.gcd M (Nat.gcd E T)*H)
    (hl : (U:ℝ)*log A+S*log B=E*log 2+T*log 3)
    {a b c : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hab : a+b≤3.82) (hbc : b*(1+c)≤1.81) (hc' : c≤1.46)
    (hS : (S:ℝ)≤c*M*log p)
    (hx : (U:ℝ)*log A*H+S*log A*(β.natAbs:ℝ) ≤ (a-1)*M*log p*H)
    (hy : (H:ℝ)*log B+β.natAbs*log A ≤ b*H) :
    Nonempty (InvBases89 p M E T H) := by
  letI : Fact p.Prime := ⟨h.hp⟩
  obtain ⟨u,v,hu,he⟩ := normalize86 hα hr
  let j := α.natAbs
  have hj : 0<j := Int.natAbs_pos.mpr hα
  have hjH : (j:ℝ)≤H := by exact_mod_cast hα'
  have hp0 : 0 < log p := by linarith only [h.hpL]
  have hm : (0:ℝ)<M := by exact_mod_cast h.hm
  have ha0 : 0 ≤ log A := log_nonneg (by exact_mod_cast hA)
  have hb0 : 0 ≤ log B := log_nonneg (by exact_mod_cast hB)
  have hza : (A:ZMod p) ≠ 0 :=
    fun hu => Nat.not_dvd_of_pos_of_lt hA hAp ((ZMod.natCast_eq_zero_iff _ _).mp hu)
  have hzb : (B:ZMod p) ≠ 0 :=
    fun hu => Nat.not_dvd_of_pos_of_lt hB hBp ((ZMod.natCast_eq_zero_iff _ _).mp hu)
  have hu' : |(u:ℝ)| = (β.natAbs:ℝ) := by rw [← hu,Int.cast_natAbs,Int.cast_abs]
  have hu1 := signedLogs86 A hA u
  have hv1 := signedLogs86 A hA v
  refine ⟨⟨S,j,A^(-v).toNat,A^v.toNat,B^j*A^(-u).toNat,A^u.toNat,
    a,b,c,ha,hb,hc,hab,hbc,hc',hj,hα',hg,hS,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [Nat.cast_pow];exact pow_ne_zero _ hza
  · rw [Nat.cast_pow];exact pow_ne_zero _ hza
  · rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
    exact mul_ne_zero (pow_ne_zero _ hzb) (pow_ne_zero _ hza)
  · rw [Nat.cast_pow];exact pow_ne_zero _ hza
  · have hh := abs_add_le ((j:ℝ)*U) ((u:ℝ)*S)
    change (j:ℝ)*U+(u:ℝ)*S=(v:ℝ)*M at he
    rw [he, abs_mul, abs_of_pos hm, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j),
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) U), abs_mul, hu', abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) S)] at hh
    have hcost : |(v:ℝ)| * log A ≤ (a-1)*log p*H := by
      apply le_of_mul_le_mul_right _ hm
      linarith only [mul_le_mul_of_nonneg_right hh ha0, hx,
        mul_le_mul_of_nonneg_right hjH (show 0≤(U:ℝ)*log A by positivity)]
    linarith only [hv1.2,hcost,mul_le_mul_of_nonneg_right hjH hp0.le]
  · rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity), Nat.cast_pow B j,log_pow]
    have hu2 := hu1.2
    rw [hu'] at hu2
    linarith only [hu2,hy,mul_le_mul_of_nonneg_right hjH hb0]
  · rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity), Nat.cast_pow B j,log_pow]
    change (j:ℝ)*U+(u:ℝ)*S=(v:ℝ)*M at he
    field_simp
    linarith only [congrArg (fun t : ℝ => t*log A) he,
      congrArg (fun t : ℝ => t*M) hv1.1, congrArg (fun t : ℝ => t*S) hu1.1,
      congrArg (fun t : ℝ => t*j) hl]

end
section
open Stage86
open Stage85 Real
variable {p d M E T : ℕ}

/-- The size estimates used when one short-relation coefficient
    vanishes and when neither vanishes. -/
theorem invRatios89 (H : Narrow89 p d M E T) :
    (E:ℝ) ≤ 1.46*M*log p ∧ (T:ℝ) ≤ 0.00001*M*log p ∧
    ((E:ℝ)+T)*log 2 ≤ 1.02*M*log p ∧ (T:ℝ)*log 3 ≤ 0.01*M*log p := by
  have hp : 0<log p := by linarith only [H.hpL]
  have hm := mul_le_mul_of_nonneg_right H.mlo hp.le
  have hM : 0≤(M:ℝ)*log p := by positivity
  have ht : (T:ℝ) ≤ 0.00001*M*log p := by
    have hu : (600:ℝ)*(1000*(⌈log d⌉₊:ℝ))^2 < M := by exact_mod_cast invRelationScale89 H
    have hc : log d ≤ (⌈log d⌉₊:ℝ) := Nat.le_ceil _
    have hl := H.lower
    have hc' : (log d+4)^2 ≤ (2*(⌈log d⌉₊:ℝ))^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have hh : (log d+4)^2 ≤ 0.00001*M := by
      linarith only [hu,hc',sq_nonneg (⌈log d⌉₊:ℝ)]
    exact H.tb.trans (mul_le_mul_of_nonneg_right hh hp.le)
  have he : (E:ℝ) ≤ 1.46*M*log p := by
    have h2 : (0.693:ℝ)≤log 2 := by linarith only [log_two_gt_d9]
    linarith only [hm,H.eb,hM,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) E)]
  refine ⟨he,ht,?_,?_⟩
  · have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith only [hm,H.eb,hM,ht,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) T)]
  · have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
    linarith only [ht,hM,mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℝ) T)]

end
section
open Stage86
open Stage85 Real
set_option maxHeartbeats 1500000

theorem invBases89 {p d M E T h : ℕ} (H : Narrow89 p d M E T)
    (hs : Short86 M E T h) : Nonempty (InvBases89 p M E T (1000*h)) := by
  let L := 1000*h
  obtain ⟨α,β,γ,hr,hpos,hb⟩ := hs
  have hp := invPrime89 H
  have hg := invRelationGcd89 H hr hpos hb
  obtain ⟨he,ht,hx,hy⟩ := invRatios89 H
  have hl : 0 ≤ (L:ℝ) := by positivity
  have h2 : log 2 ≤ 0.7 := by linarith only [log_two_lt_d9]
  have h3 : log 3 ≤ 1.1 := by linarith only [Stage78.logThreeUpper78]
  by_cases ha : α=0
  · rw [if_pos ha] at hg
    subst α
    have hr' : β*T+(0:ℤ)*E=γ*M := by rw [add_comm];exact hr
    have hn : β≠0 := by intro h; simp [h] at hpos
    apply invSignedBases89 (H:=L) (A:=3) (B:=2) (a:=1.01) (b:=0.7) (c:=1.46) H
      (by decide) hp (by decide) (by omega) hn (le_trans (le_max_right _ _) hb) hr' hg
      (by push_cast;ring) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) he
    · norm_num
      linarith only [mul_le_mul_of_nonneg_right hy hl]
    · norm_num
      linarith only [mul_le_mul_of_nonneg_left h2 hl]
  · rw [if_neg ha] at hg
    apply invSignedBases89 (H:=L) (A:=2) (B:=3) (a:=2.02) (b:=1.8) (c:=0.00001) H
      (by decide) (by omega) (by decide) hp ha (le_trans (le_max_left _ _) hb) hr hg
      (by push_cast;rfl) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ht
    · have hβ : (β.natAbs:ℝ)≤L := by exact_mod_cast (le_max_right _ _).trans hb
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hx hl,
        mul_le_mul_of_nonneg_left hβ (show 0≤(T:ℝ)*log 2 by positivity)]
    · have hβ : (β.natAbs:ℝ)≤L := by exact_mod_cast (le_max_right _ _).trans hb
      push_cast
      linarith only [mul_le_mul_of_nonneg_left h3 hl,
        mul_le_mul_of_nonneg_left h2 hl, mul_le_mul_of_nonneg_right hβ
          (show 0≤log 2 by positivity)]

end

end Stage89
