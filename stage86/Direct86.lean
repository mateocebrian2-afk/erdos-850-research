import Close86

namespace Stage86
open Real Cubic850 Stage80 Stage84 Stage85
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6500

-- Adapted from the small-prime reduction in stage 85. Here it is
-- applied to the other orientation and has no upper bound on p.
private theorem floorDirect86 {p q a b c d t r : ℕ}
    (H : (p,q,a,b,c,d,t,3,r) ∈ Family850) {w : ℝ} (hw : w < 6250)
    (he : w*log p=(t:ℝ)*log 3) : 40000 ≤ p := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := H
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hdiv,hndiv⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho ht hx hy
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hpl := log_pos (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
  have hnd : ¬ p∣t-3 := by
    intro hh
    have hl := (hdiv hh).2.2.2
    have hlt : p^6250 < 3^t := hl.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    have hlog := log_lt_log (by positivity : 0<(p:ℝ)^6250)
      (by exact_mod_cast hlt : (p:ℝ)^6250<3^t)
    rw [Real.log_pow,Real.log_pow] at hlog
    push_cast at hlog
    linarith only [hlog,he,mul_lt_mul_of_pos_right hw hpl]
  letI : Fact p.Prime := ⟨hp⟩
  by_contra! hsmall
  have hp6 := Nat.le_of_dvd hb h6
  have hg := Nat.one_lt_pow (by omega : p-1 ≠ 0) (by decide : 1 < 3)
  have hval := (hndiv hnd).1
  exact base_cube_test h5 hsmall (hp.odd_of_ne_two (by omega))
    ((padicValNat_dvd_iff_le (by omega)).mpr (by omega))


/-- The ternary estimate gives a large ratio even in the part
    of the direct orientation where d is smaller than b. -/
theorem ratioDirect86 {p q a b c d t r : ℕ}
    (H : (p,q,a,b,c,d,t,3,r) ∈ Family850) (hac : a≤c) (hmin : 630≤min b d) :
    26666664*min b d < b := by
  let m := min b d
  have H' := H
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := H'
  obtain ⟨_,_,_,_,_,_,_,_,hdiv,_⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho ht hx hy
  rw [min_eq_left hac] at hdiv
  have hpow : 2^(a-2)≤t-3 := Nat.le_of_dvd (by omega) hdiv
  have hbin : 2^a ≤ 4*(t-3) := by
    rw [show 2^a=4*2^(a-2) by
      rw [show 4=(2:ℕ)^2 by decide, ←pow_add,Nat.add_sub_cancel' (by omega)]]
    omega
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hhalf⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc h6 hb (by omega) hr (by omega) hu ho hx hy
  rw [Nat.sub_eq_zero_of_le (by omega : 3≤t),Nat.add_zero] at hhalf
  have h3 : p^(2*m) ≤ 3^t := by
    rw [Nat.mul_comm 2 m,pow_mul]
    exact (Nat.pow_le_pow_left hhalf.le 2).trans (by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega))
  let w := (t:ℝ)*log 3/log p
  have h14 : 1.4*log 3 ≤ log p := by
    have h' : (3:ℝ)^7 ≤ (p:ℝ)^5 := (show (3:ℝ)^7 ≤ 5^5 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h5) _)
    have h'' := log_le_log (by norm_num : (0:ℝ) < 3^7) h'
    rw [Real.log_pow,Real.log_pow] at h''
    push_cast at h''
    linarith only [h'']
  have hP : 1 ≤ log p := by linarith only [h14,Cubic850.Dir23.logThree.1]
  have pp := hp.pos
  have hp0 : 0<(p:ℝ) := by positivity
  have hpl : 0 < log p := by linarith only [hP]
  have h3p : 0 < log 3 := by positivity
  have he : w*log p=(t:ℝ)*log 3 := div_mul_cancel₀ _ hpl.ne'
  have hw : 1260 ≤ w := by
    have hL := log_le_log (by positivity : 0<(p:ℝ)^(2*m))
      (show (p:ℝ)^(2*m)≤(3:ℝ)^t by exact_mod_cast h3)
    rw [Real.log_pow,Real.log_pow] at hL
    push_cast at hL
    have hb' : (630:ℝ)≤m := by exact_mod_cast hmin
    exact (le_div_iff₀ hpl).mpr (by linarith only [hL,mul_le_mul_of_nonneg_right hb' hpl.le])
  have hw0 : 0<w := by linarith only [hw]
  have htw : 1.4*w≤t := by
    apply le_of_mul_le_mul_right _ h3p
    linarith only [he,mul_le_mul_of_nonneg_left h14 hw0.le]
  have htwo : 2^a < 3^t := by
    have hg (l : ℕ) (hl : 2 ≤ l) : 4*l < 3^l := by
      induction l,hl using Nat.le_induction with
      | base => decide
      | succ l hl ih => rw [pow_succ]; omega
    exact hbin.trans_lt ((Nat.mul_le_mul_left 4 (Nat.sub_le t 3)).trans_lt (hg t (by omega)))
  have htwo' := log_lt_log (by positivity : 0<(2:ℝ)^a)
    (by exact_mod_cast htwo : (2:ℝ)^a<3^t)
  rw [Real.log_pow,Real.log_pow] at htwo'
  have hYlow : (t:ℝ)*log 3<(c:ℝ)*log 2+(d:ℝ)*log p := by
    have hqu : 3≤q^3 := (show 3≤q by omega).trans
      (by simpa using Nat.pow_le_pow_right hq.pos (by decide : 1≤3))
    have hh := Nat.mul_le_mul_left (3^t) hqu
    rw [←hy] at hh
    have ht' : 0<(3:Nat)^t := by positivity
    rw [←Real.log_pow,←Real.log_pow,←Real.log_pow,←Real.log_mul (by positivity) (by positivity)]
    exact log_lt_log (by positivity) (by exact_mod_cast (show 3^t<2^c*p^d by omega))
  have hqle : q ≤ 2^a*p^b := by
    have hu := Nat.mul_le_mul_right q (show 2≤3^r from
      (show 2≤3 by decide).trans (by simpa using Nat.pow_le_pow_right (by decide : 0<3) (show 1≤r by omega)))
    omega
  have hql : log q ≤ (a:ℝ)*log 2+(b:ℝ)*log p := by
    rw [←Real.log_pow,←Real.log_pow,←Real.log_mul (by positivity) (by positivity)]
    exact log_le_log (by exact_mod_cast hq.pos) (by exact_mod_cast hqle)
  have hL := log_le_log (by positivity : 0<(p:ℝ)^(2*m))
    (show (p:ℝ)^(2*m)≤(3:ℝ)^t by exact_mod_cast h3)
  rw [Real.log_pow,Real.log_pow] at hL
  push_cast at hL
  by_contra! hsmall
  have hbm : (b:ℝ) ≤ 26666664*m := by exact_mod_cast hsmall
  have hbp := mul_le_mul_of_nonneg_right hbm hpl.le
  have hYhigh : (c:ℝ)*log 2+(d:ℝ)*log p < 40000001*(t:ℝ)*log 3 := by
    have hq0 := hq.pos
    have hu := log_lt_log (by positivity : 0<(2:ℝ)^c*p^d)
      (show (2:ℝ)^c*p^d < 3^t*(q:ℝ)^3 by exact_mod_cast (show 2^c*p^d<3^t*q^3 by omega))
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow] at hu
    push_cast at hu
    linarith only [hu,hql,htwo',hL,hbp, mul_pos (show (0:ℝ)<t by exact_mod_cast (show 0<t by omega)) h3p]
  have hpos : 0<(t:ℝ)*log 3 := by rw [←he]; positivity
  have hup : w < 6250 := by
    by_contra! hl
    have hcub := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤6250) hl 3
    have hbig := noPlan80 H hw0 he hYlow (by linarith only [hcub] : (1:ℝ)≤32*w^3)
      (reuse85 hl htw)
    rw [mul_assoc] at hbig hYhigh
    exact hbig.not_ge (hYhigh.le.trans (mul_le_mul_of_nonneg_right (by linarith only [hcub]) hpos.le))
  have h40 := floorDirect86 H hup he
  have h9 := log_le_log (by norm_num : (0:ℝ)<3^9)
    (by exact_mod_cast ((by decide : (3:ℕ)^9 ≤ 40000).trans h40) : (3:ℝ)^9 ≤ p)
  rw [Real.log_pow] at h9
  push_cast at h9
  have h9t : 9*w ≤ t := by
    apply le_of_mul_le_mul_right _ h3p
    linarith only [he,mul_le_mul_of_nonneg_left h9 hw0.le]
  have hbig := noPlan80 H hw0 he hYlow (by norm_num : (1:ℝ)≤40000001)
    (smallPlan85 t w hw (by linarith only [hup]) h9t)
  exact hbig.not_ge hYhigh.le

theorem direct86 {p q a b c d t r : ℕ}
    (H : (p,q,a,b,c,d,t,3,r) ∈ Family850) (hac : a≤c) (hbd : b≤d) : False := by
  have hl := ratioDirect86 H hac (by rw [min_eq_left hbd]; exact family84 H)
  rw [min_eq_left hbd] at hl
  omega

/-- The two orientations together force the strict lower branch. -/
theorem strict86 {p q a b c d t r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hb : 6 ∣ b) (hb0 : 0 < b)
    (hd : 0 < d) (hr : 0 < r) (ht : 0 < t)
    (hx : 2^a*p^b+1=3^r*q) (hy : 2^c*p^d+1=3^t*q^3) :
    d < b ∧ a < c := by
  have hac := cubic86 hp hq h5 h11 ha hc hb hb0 hd hr ht hx hy
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hgap,_⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc hb hb0 hd hr ht (by decide) (by decide) hx hy
  have ht6 : 6<t := by omega
  obtain ⟨_,_,_,_,_,_,_,_,_,hdb,_⟩ :=
    positive_core hp hq h5 h11 ha hc hb hb0 hd hr (by decide) (by decide) ht6 hx hy
  have hl : d < b := by
    by_contra! hbd
    have := Nat.le_of_dvd hb0 hb
    exact direct86 (p:=p) (q:=q) (t:=t) (r:=r)
      ⟨hp,hq,h5,h11,ha,hc,hb,hb0,by omega,hr,by decide,by decide,ht6,hx,hy⟩ hac hbd
  exact ⟨hl,hdb hl⟩

/-- Residual region under the original hypotheses, including small d. -/
theorem residual86 {p q a b c d t r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ p) (h11 : 11 ≤ q)
    (ha : 3 ≤ a) (hc : 3 ≤ c) (hb : 6 ∣ b) (hb0 : 0 < b)
    (hd : 0 < d) (hr : 0 < r) (ht : 0 < t)
    (hx : 2^a*p^b+1=3^r*q) (hy : 2^c*p^d+1=3^t*q^3) :
    d < b ∧ a < c ∧ 630 ≤ b ∧ (d < 630 ∨ 26666664*d < b) := by
  obtain ⟨hl,ha'⟩ := strict86 hp hq h5 h11 ha hc hb hb0 hd hr ht hx hy
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hgap,_⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc hb hb0 hd hr ht (by decide) (by decide) hx hy
  refine ⟨hl,ha',?_,?_⟩
  · obtain ⟨m,rfl⟩ := hb
    have he := Stage84.lower84 hp hq h5 h11 ha hc hd hr ht (m:=m) (by omega) hx hy
    have := Nat.le_of_dvd (show 0<m by omega) (Nat.gcd_dvd_left m 221760)
    omega
  · by_cases hs : d < 630
    · exact Or.inl hs
    have H : (p,q,a,b,c,d,t,3,r) ∈ Family850 :=
      ⟨hp,hq,h5,h11,ha,hc,hb,hb0,by omega,hr,by decide,by decide,by omega,hx,hy⟩
    exact Or.inr (by simpa [min_eq_right hl.le] using ratioDirect86 H ha'.le (by omega))

end Stage86
#print axioms Stage86.ratioDirect86
#print axioms Stage86.residual86
#print axioms Stage86.direct86
#print axioms Stage86.strict86
