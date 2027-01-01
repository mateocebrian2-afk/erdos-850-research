import Project88
import Box89

namespace Stage90
open Cubic850 Stage84 Stage88 Stage89 Real
set_option maxHeartbeats 2400000

/-- Finite target of the independent enumeration. Each auxiliary field
    may use a different local witness, with the exponents held fixed. -/
def Row90 (M u A D R T : ℕ) : Prop :=
  9 ≤ u ∧ u < 4410 ∧ u % 6 = 3 ∧ (A=1 ∨ A=5) ∧ D < M/6 ∧ R < M/6 ∧
  (D%6=1 ∨ D%6=5) ∧ T % 2 = 0 ∧ T % 3 ≠ 0 ∧ u < T ∧ T+u < 40320 ∧
  T.Coprime u ∧ Good88 M 39999 A 1 D u R T

private theorem residue90 (x y : ℕ) {M : ℕ} (hM : 0 < M) :
    ∃ r : ℕ, r < M ∧ r+y ≡ x [MOD M] := by
  refine ⟨(x+(M-1)*y)%M,Nat.mod_lt _ hM,?_⟩
  apply (Nat.ModEq.add_right y (show (x+(M-1)*y)%M ≡ x+(M-1)*y [MOD M] from
    Nat.mod_mod _ _)).trans
  rw [add_assoc, ←Nat.succ_mul, show (M-1).succ=M by omega]
  exact Nat.add_mul_mod_self_left _ _ _

/-- In addition to reducing R and T we may reduce d modulo M/6. -/
theorem reduceD90 {M N L A d u R T : ℕ} (h6 : 6 ∣ M) (hmn : M ∣ N)
    (h : Good88 N L A 1 d u R T) :
    Good88 M L A 1 (d%(M/6)) u (R%(M/6)) (T%M) := by
  intro l hp h5 hmax hdiv
  letI : Fact l.Prime := ⟨hp⟩
  obtain ⟨y,hy,hx,hz,he⟩ := reduceGood88 h6 hmn h l hp h5 hmax hdiv
  refine ⟨y,hy,hx,hz,?_⟩
  rw [sixPower84 hy hdiv h6 (show d%(M/6) ≡ d [MOD M/6] from Nat.mod_mod _ _)]
  exact he

theorem project90 {p q a c d t u r M : ℕ}
    (H : (p,q,a,6,c,d,t,u,r) ∈ Family850) (hbd : 6 < d)
    (hu9 : 9 ≤ u) (h3 : 3 ∣ u) (ht40 : t < 40320)
    (h36 : 36 ∣ M) (hM : 0 < M) : ∃ A D R, Row90 M u A D R (t-u) := by
  have hp40 : 40000 ≤ p := by
    rcases le_or_gt a c with hac|hca
    · exact (dirStrip89 H hbd hac).1
    rcases le_or_gt p (3^32) with hmax|hlarge
    · have hP := log_pos (show (1:ℝ)<p by exact_mod_cast H.1.one_lt)
      apply Stage87.floor87 H _ (div_mul_cancel₀ _ hP.ne')
      linarith only [(smallBounds89 H hca hmax).1]
    exact (by decide : 40000 ≤ (3:ℕ)^32).trans hlarge.le
  have hu4 := (box89 H hbd hu9).2.1
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := H
  obtain ⟨hr1,_,hot,hcop,_,hao,h3a,hq17,_⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc h6 hb (by omega) hr (by omega) hu ho hx hy
  obtain ⟨_,_,_,_,hd6,_⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho ht hx hy
  rw [hr1,pow_one] at hx
  obtain ⟨R,hRM,hR⟩ := residue90 c (a/6*d) (by omega : 0 < M/6)
  have hg : Good88 M 39999 (a%6) 1 d u R (t-u) := by
    apply local88 (B:=1) hp hq hx hy (by simp) (by omega)
      (by simpa using hR) (by rw [Nat.sub_add_cancel (by omega : u≤t)])
    intro l hl h5' hL hdiv
    constructor <;> omega
  have hc' : (t-u).Coprime u := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_sub_self_left (by omega)]
    exact hcop.gcd_eq_one
  have ht3 := Nat.prime_three.coprime_iff_not_dvd.mp (hc'.coprime_dvd_right h3).symm
  have ha1 := Nat.odd_iff.mp hao
  have hu1 := Nat.odd_iff.mp ho
  have ht1 := Nat.odd_iff.mp hot
  have hd' : d%(M/6)%6 = d%6 := Nat.mod_mod_of_dvd d (by omega : 6 ∣ M/6)
  refine ⟨a%6,d%(M/6),R,hu9,hu4,by omega,by omega,Nat.mod_lt _ (by omega),
    hRM,by omega,by omega,by omega,by omega,by omega,hc',?_⟩
  intro l hl h5' hL hdiv
  letI : Fact l.Prime := ⟨hl⟩
  obtain ⟨y,hy,hx,hz,he⟩ := hg l hl h5' hL hdiv
  refine ⟨y,hy,hx,hz,?_⟩
  rw [sixPower84 hy hdiv (by omega : 6 ∣ M)
    (show d%(M/6) ≡ d [MOD M/6] from Nat.mod_mod _ _)]
  exact he

open Stage80 Stage85 Stage87
variable {p q a b c d t u r : ℕ} {w : ℝ}

private theorem planDirect90 (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hp : 40000 ≤ p) (hw : 266 ≤ w) (he : w*log p=(t:ℝ)*log 3) :
    420*w < log ((2:ℝ)^c*p^d+1)/log p := by
  have hw0 : 0<w := by linarith only [hw]
  have h9 := log_le_log (by norm_num : (0:ℝ)<3^9)
    (by exact_mod_cast ((by decide : (3:ℕ)^9 ≤ 40000).trans hp) : (3:ℝ)^9 ≤ p)
  rw [Real.log_pow] at h9
  push_cast at h9
  have h9t : 9*w ≤ t := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<log 3 by positivity)
    linarith only [he,mul_le_mul_of_nonneg_left h9 hw0.le]
  rcases le_total w 6250 with h|h
  · exact dirHeight89 H hw0 he (by norm_num : (1:ℝ)≤420) (plan87 t w hw h h9t)
  have hcub := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤6250) h 3
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hcub] : 420 ≤ 32*w^3) hw0.le)
    (dirHeight89 H hw0 he (by linarith only [hcub] : (1:ℝ) ≤ 32*w^3)
      (reuse85 h (by linarith only [h9t,hw0])))

/-- The direct width in Stage 89, exposed separately for the shift test. -/
theorem directWidth90 (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hbd : b < d) (hac : a ≤ c) : (t:ℝ)*log 3/log p < 266 := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := id H
  obtain ⟨hr1,_,_,htc,_,_,_,_,hpq,_,_,_,_,hhalf⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc h6 hb (by omega) hr (by omega) hu ho hx hy
  obtain ⟨_,_,_,_,_,_,_,_,hdiv,_⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho ht hx hy
  obtain ⟨h40,h2p⟩ := dirStrip89 H hbd hac
  have hx' : 2^a*p^b+1=3*q := by simpa [hr1] using hx
  have hqle := post_balance850 h40 ha hac ht h2p hdiv hx'
  rw [Nat.sub_eq_zero_of_le (by omega : u≤t),Nat.add_zero] at hhalf
  let w := (t:ℝ)*log 3/log p
  let z := log q/log p
  obtain ⟨hw,_,hbl,hdw,hbw,hY⟩ := norm_log850 h5 h11 (by omega) hu hpq hy hhalf
  rw [min_eq_left hbd.le] at hbw
  change (b:ℝ)<z at hbl
  change 2*(b:ℝ)<w at hbw
  change (d:ℝ)<w+u*z at hdw
  change log ((2:ℝ)^c*p^d+1)/log p = w+u*z at hY
  have hpl := log_pos (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
  have he : w*log p=(t:ℝ)*log 3 := div_mul_cancel₀ _ hpl.ne'
  have hz : z < (b:ℝ)+2 := by
    have hh := log_lt_log (by exact_mod_cast hq.pos : (0:ℝ)<q)
      (by exact_mod_cast hqle : (q:ℝ)<(p:ℝ)^(b+2))
    rw [log_pow] at hh
    push_cast at hh
    exact (div_lt_iff₀ hpl).mpr hh
  obtain ⟨hb132,_,hu535,_⟩ := direct89 H hbd hac
  have hz134 : z ≤ 134 := by
    linarith only [hz,show (b:ℝ)≤132 by exact_mod_cast hb132]
  have hprod := mul_le_mul_of_nonneg_left hz134 (Nat.cast_nonneg u : (0:ℝ)≤u)
  by_contra! h
  have hbig := planDirect90 H h40 h he
  rw [hY] at hbig
  linarith only [hbig,h,hprod,show (u:ℝ)≤535 by exact_mod_cast hu535]

/-- At p ≤ 3^32 the bounded shift applies in both binary orientations. -/
theorem boundedShift90 (H : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hbd : b < d) (hmax : p ≤ 3^32) : t < 40320 := by
  rcases le_or_gt a c with hac|hca
  · have hP := log_pos (show (1:ℝ)<p by exact_mod_cast H.1.one_lt)
    have h3 := log_pos (by norm_num : (1:ℝ)<3)
    have hh := (div_lt_iff₀ hP).mp (directWidth90 H hbd hac)
    have hlog := log_le_log (by exact_mod_cast H.1.pos : (0:ℝ)<p)
      (by exact_mod_cast hmax : (p:ℝ) ≤ (3:ℝ)^32)
    rw [log_pow] at hlog
    push_cast at hlog
    have hh' : (t:ℝ) < 40320 :=
      lt_of_mul_lt_mul_right (by linarith only [hh,hlog,h3] : (t:ℝ)*log 3<40320*log 3) h3.le
    exact_mod_cast hh'
  exact (smallBounds89 H hca hmax).2.2.1

/-- Conditional only. The independent C++ computation concerns the
    explicit finite premise; no verification of that premise is assumed. -/
theorem ofProject90 {p q a c d t u r : ℕ}
    (hs : ∀ u A D R T, ¬ Row90 588107520 u A D R T)
    (H : (p,q,a,6,c,d,t,u,r) ∈ Family850) (hbd : 6 < d)
    (hu9 : 9 ≤ u) (h3 : 3 ∣ u) : 3^32 < p ∧ 40320 ≤ t := by
  have ht : 40320 ≤ t := by
    by_contra! h
    obtain ⟨A,D,R,hg⟩ := project90 H hbd hu9 h3 h (by decide : 36 ∣ 588107520) (by decide)
    exact hs _ _ _ _ _ hg
  refine ⟨?_,ht⟩
  by_contra! hp
  exact ht.not_gt (boundedShift90 H hbd hp)

end Stage90
#print axioms Stage90.reduceD90
#print axioms Stage90.project90
#print axioms Stage90.directWidth90
#print axioms Stage90.boundedShift90
#print axioms Stage90.ofProject90
