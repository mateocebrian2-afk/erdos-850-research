import Range84
import Small85
namespace Stage85
open Cubic850 Stage79 Stage80 Stage84 Real
set_option maxHeartbeats 1800000

private theorem scale85 {q a b : ℕ} {X Y : ZMod q} (H : X^a*Y^b=1) (k : ℕ) :
    X^(a*k)*Y^(b*k)=1 := by rw [pow_mul,pow_mul,←mul_pow,H,one_pow]

private theorem common85 {q a b i j : ℕ} {X Y : ZMod q}
    (hoX : IsOfFinOrder X) (hoY : IsOfFinOrder Y) (hab : a.Coprime b) (H : X^a*Y^b=1) :
    X^i*Y^j=1 ↔ Nat.lcm (orderOf X) (orderOf Y) ∣ detAbs850 a b i j := by
  rw [Nat.lcm_dvd_iff,←det_mod_iff,←det_mod_iff,←hoX.pow_eq_pow_iff_modEq,
    ←hoY.pow_eq_pow_iff_modEq]
  constructor
  · intro h
    constructor
    · apply (hoY.isUnit.pow (b*j)).mul_right_cancel
      rw [Nat.mul_comm b i,scale85 H j,Nat.mul_comm b j,scale85 h b]
    · apply (hoX.isUnit.pow (a*i)).mul_left_cancel
      rw [scale85 H i,Nat.mul_comm a i,Nat.mul_comm a j,scale85 h a]
  · rintro ⟨hXI,hYI⟩
    have ha : (X^i*Y^j)^a = 1 := by
      rw [mul_pow,←pow_mul X,←pow_mul Y,Nat.mul_comm i a,Nat.mul_comm j a,
        ←hYI,scale85 H i]
    have hb : (X^i*Y^j)^b = 1 := by
      rw [mul_pow,←pow_mul X,←pow_mul Y,Nat.mul_comm i b,Nat.mul_comm j b,
        hXI,scale85 H j]
    have hr := pow_gcd_eq_one _ ha hb
    rwa [hab.gcd_eq_one,pow_one] at hr

private theorem size85 {q a b c d l : ℕ}
    (h70 : 70^3 < q) (hs : (b*c+a*d)^3 < q)
    (hneq : b*c ≠ a*d) (hld : l ∣ detAbs850 a b c d) : 70*l^2 < q := by
  have hlim := Nat.le_of_dvd (by unfold detAbs850; omega : 0 < detAbs850 a b c d) hld
  have hl3 := (Nat.pow_le_pow_left (by unfold detAbs850 at hlim; omega : l ≤ b*c+a*d) 3).trans_lt hs
  rcases le_total 70 l with h|h
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right (l^2) h) (by rwa [← pow_succ'])
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left 70 (Nat.pow_le_pow_left h 2)) (by rwa [← pow_succ'])

private theorem scaledDet85 {a b c d m i j l : ℕ}
    (hi : c+a*m=l*i) (hj : d+b*m=l*j) :
    l*detAbs850 a b i j = detAbs850 a b c d := by
  have he : l*(b*i)+a*d = l*(a*j)+b*c := by
    calc
      _ = b*(l*i)+a*d := by ring
      _ = a*(l*j)+b*c := by rw [←hi,←hj]; ring
      _ = _ := by ring
  unfold detAbs850
  rw [Nat.mul_add,Nat.mul_sub,Nat.mul_sub]
  omega


private theorem height85 {q t l : ℕ} (hq : 0<q) (h : 3^t ≤ q^2) (hl : 5 ≤ l) :
    3^t*q^3 ≤ 3^(2*l)*q^l := by
  calc
    _ ≤ q^2*q^3 := Nat.mul_le_mul_right _ h
    _ = q^5 := (pow_add q 2 3).symm
    _ ≤ q^l := Nat.pow_le_pow_right hq hl
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

/-- If both heights are controlled, the lattice of the signed relations
    modulo q has exactly the absolute determinant as its index. -/
theorem periodLattice85 {p q a b c d t r : ℕ}
    (H : (p,q,a,b,c,d,t,3,r) ∈ Family850)
    (htp : t < 2*p) (hh : 3^t ≤ q^2) :
    let D := detAbs850 a b c d
    0<D ∧ 2*D ∣ q-1 ∧ Nat.lcm (orderOf ((2:ZMod q)^2)) (orderOf ((p:ZMod q)^2)) = D ∧
    ∀ i j : ℕ, ((2:ZMod q)^i*p^j)^2=1 ↔ D ∣ detAbs850 a b i j := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,htu,hx,hy⟩ := H
  obtain ⟨hr1,_,row,_,_,_,_,hchoice⟩ :=
    index_strip hp hq h5 h11 ha hc h6 hb hd hr hu ho htu htp hx hy
  have hdq := hchoice.resolve_right (fun h => h.2.not_ge (height85 hq.pos hh h.1))
  have hneq : b*c ≠ a*d := fun he => row.unit_p (he ▸ Nat.ModEq.refl _)
  have hD : 0<detAbs850 a b c d := by unfold detAbs850; omega
  obtain ⟨_,hab,hcd,_,_,_⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho htu hx hy
  rw [hr1,pow_one] at hx
  obtain ⟨_,hod,h3,_⟩ := local_branch850 hp hq h5 h11 ha hc h6 hb hd hu ho htu htp hx hy hdq
  have hp6 := (Nat.pow_le_pow_right hp.pos (show 6 ≤ b by omega)).trans_lt (bridge_q h5 ha hx)
  have hpq := (show p<q by
    have hh' := Nat.pow_le_pow_right hp.pos (show 1 ≤ 6 by decide)
    rw [pow_one] at hh'
    exact hh'.trans_lt hp6)
  have h70 : 70^3 < q := lt_trans (by decide : 70^3 < 40000^6)
    ((Nat.pow_le_pow_left row.big 6).trans_lt hp6)
  have hsum : (b*c+a*d)^3 < q := by
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : b*c+a*d ≤ b*c+a*d+c+d) 3) row.small
  letI : Fact q.Prime := ⟨hq⟩
  let X := (2:ZMod q)^2
  let Y := (p:ZMod q)^2
  have hX : X ≠ 0 := by
    have hn : ¬q ∣ 2 := fun hd => (by omega : ¬q ≤ 2) (Nat.le_of_dvd (by decide) hd)
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_ofNat] at hn
    exact pow_ne_zero 2 hn
  have hY : Y ≠ 0 := by
    have hn : ¬q ∣ p := fun hd => hpq.not_ge (Nat.le_of_dvd (by omega) hd)
    rw [←ZMod.natCast_eq_zero_iff] at hn
    exact pow_ne_zero 2 hn
  have sq (i j : ℕ) : ((2 : ZMod q)^i*p^j)^2=X^i*Y^j := by
    unfold X Y
    rw [mul_pow,pow_right_comm (2:ZMod q),pow_right_comm (p:ZMod q)]
  have heX : X^a*Y^b=1 := by
    have hh' := congrArg (fun z : ℕ => (z:ZMod q)) hx
    dsimp only at hh'
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
      ZMod.natCast_self,mul_zero] at hh'
    rw [←sq,eq_neg_of_add_eq_zero_left hh']
    norm_num
  have heY : X^c*Y^d=1 := by
    have hh' := congrArg (fun z : ℕ => (z:ZMod q)) hy
    dsimp only at hh'
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
      ZMod.natCast_self,zero_pow (by decide : (3:ℕ)≠0),mul_zero] at hh'
    rw [←sq,eq_neg_of_add_eq_zero_left hh']
    norm_num
  have hoX : IsOfFinOrder X := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨q-1,by omega,ZMod.pow_card_sub_one_eq_one hX⟩
  have hoY : IsOfFinOrder Y := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨q-1,by omega,ZMod.pow_card_sub_one_eq_one hY⟩
  let L := Nat.lcm (orderOf X) (orderOf Y)
  have hL : L ∣ detAbs850 a b c d := (common85 hoX hoY hab heX).mp heY
  have heq : L = detAbs850 a b c d := by
    obtain ⟨l,hl⟩ := hL
    have hlD : l ∣ detAbs850 a b c d := hl ▸ dvd_mul_left _ _
    have hl0 : 0<l := Nat.pos_of_dvd_of_pos hlD hD
    by_cases h1 : l=1
    · simpa only [h1,mul_one] using hl.symm
    have hl1 : 1<l := by omega
    have hlod := Odd.of_dvd_nat hod hlD
    have hl3 : ¬3∣l := fun h => h3 (h.trans hlD)
    have hl5 : 5 ≤ l := by have := Nat.odd_iff.mp hlod; omega
    have hsize := size85 h70 hsum hneq hlD
    obtain ⟨m,_,hml,hm,⟨i,hi⟩,⟨j,hj⟩⟩ :=
      relation_composite hl1 hab hcd (det_mod_iff.mpr hlD)
    have hg : L ∣ detAbs850 a b i j := by
      have hh' := scaledDet85 hi hj
      rw [hl,Nat.mul_comm L l] at hh'
      exact (Nat.eq_of_mul_eq_mul_left hl0 hh').symm ▸ dvd_refl _
    let T := 2^i*p^j
    have he : T^l = 2^c*p^d*(2^a*p^b)^m := by
      unfold T
      rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,
        Nat.mul_comm i l,Nat.mul_comm j l,←hi,←hj,pow_add,pow_add]
      ring
    have hheight := height85 hq.pos hh hl5
    have hlt := root_height h11 hl1 (by omega : 2^c*p^d < 3^(2*l)*q^l) hml hx he
    have hs : (T:ZMod q)^2=1 := by
      unfold T
      push_cast
      rw [sq]
      exact (common85 hoX hoY hab heX).mpr hg
    obtain ⟨z,hz,hz',hz1⟩ := signed_root hq hlod (Or.inr hs) hu hx hy he
    have htay := taylor_general hq h11 hml hz' hz1
    rw [Nat.cast_sub hml.le] at htay
    exact False.elim (comp_obstruction hq hl1 hl3 hsize hm hml hz hlt htay)
  refine ⟨hD,hdq,heq,?_⟩
  intro i j
  rw [sq,←heq]
  exact common85 hoX hoY hab heX

private theorem extract85 {q D y : ℕ} (X : ZMod q) (hD : 0<D)
    (h : ∀ n : ℕ, X^n=1 ↔ D ∣ y*n) :
    orderOf X = D / Nat.gcd D y := by
  have h0 := Nat.gcd_pos_of_pos_left y hD
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one,h]
    exact (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left D y) h0).mp
      (by exact dvd_refl _) |>.trans
        (Nat.mul_dvd_mul (Nat.gcd_dvd_right D y) (dvd_refl _))
  · have hh := (h (orderOf X)).mp (pow_orderOf_eq_one X)
    apply (Nat.coprime_div_gcd_div_gcd h0).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left h0
    rw [←Nat.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left D y),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right D y)]
    exact hh

private theorem factor85 {a b c d : ℕ} (hab : a.Coprime b) :
    Nat.gcd (detAbs850 a b c d) b = Nat.gcd b d ∧
    Nat.gcd (detAbs850 a b c d) a = Nat.gcd a c := by
  constructor
  · rw [Nat.gcd_comm b d,←hab.gcd_mul_left_cancel d]
    apply Nat.dvd_antisymm
    · have h := det_mod_iff.mpr (Nat.gcd_dvd_left (detAbs850 a b c d) b)
      have hd := dvd_mul_of_dvd_left (Nat.gcd_dvd_right (detAbs850 a b c d) b) c
      exact Nat.dvd_gcd (Nat.modEq_zero_iff_dvd.mp (h.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
        (Nat.gcd_dvd_right _ _)
    · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
      exact det_mod_iff.mp ((Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right (a*d) b) c)).trans
        (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left (a*d) b)).symm)
  · rw [Nat.gcd_comm a c,←hab.symm.gcd_mul_left_cancel c]
    apply Nat.dvd_antisymm
    · have h := det_mod_iff.mpr (Nat.gcd_dvd_left (detAbs850 a b c d) a)
      have hd := dvd_mul_of_dvd_left (Nat.gcd_dvd_right (detAbs850 a b c d) a) d
      exact Nat.dvd_gcd (Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr hd)))
        (Nat.gcd_dvd_right _ _)
    · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
      exact det_mod_iff.mp ((Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left (b*c) a)).trans
        (Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right (b*c) a) d)).symm)

/-- The two comparison inequalities needed to identify the period
    hold across the inverse branch, with no additional bound on p. -/
theorem inverseHeights85 {p q a b c d t r : ℕ}
    (H : (p,q,a,b,c,d,t,3,r) ∈ Family850)
    (hca : c<a) : t<2*p ∧ 3^t≤q^2 := by
  have hpmin := small85 H hca
  have ht := (shift79 H hpmin hca).2.1
  have htp : t<2*p := by have := (show t≤(670*t)^2 by nlinarith).trans_lt ht; omega
  refine ⟨htp,?_⟩
  obtain ⟨w,he,hw,_⟩ := inverseShift84 H hpmin hca
  have hg := (growth80 H hpmin hca he (by linarith only [hw])).1
  have hlt : 36 ≤ √w :=
    (le_sqrt (by norm_num) (by linarith only [hw])).mpr (by linarith only [hw])
  have hb := large80 hlt
  rw [sq_sqrt (by linarith only [hw])] at hb
  have hlog := Real.log_pos (show (1:ℝ)<p by exact_mod_cast (show 1<p by omega))
  have hq := (show q.Prime from H.2.1).pos
  have heq : (3:ℝ)^t ≤ q^2 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    push_cast at hg ⊢
    linarith only [he,hg, mul_le_mul_of_nonneg_right hb hlog.le,
      mul_pos (show 0<w by linarith only [hw]) hlog]
  exact_mod_cast heq

/-- In the inverse cubic branch the growth estimate puts the determinant
    within the scope of the exact signed-relation theorem. -/
theorem inverseLattice85 {p q a b c d t r : ℕ}
    (H : (p,q,a,b,c,d,t,3,r) ∈ Family850)
    (hca : c<a) :
    let D := detAbs850 a b c d
    0<D ∧ 2*D ∣ q-1 ∧ Nat.lcm (orderOf ((2:ZMod q)^2)) (orderOf ((p:ZMod q)^2)) = D ∧
    ∀ i j : ℕ, ((2:ZMod q)^i*p^j)^2=1 ↔ D ∣ detAbs850 a b i j := by
  obtain ⟨htp,hh⟩ := inverseHeights85 H hca
  exact periodLattice85 H htp hh

/-- Exact projected orders, retaining all common factors of the two
    exponents on each axis. -/
theorem axisOrders85 {p q a b c d t r : ℕ}
    (H : (p,q,a,b,c,d,t,3,r) ∈ Family850)
    (hca : c<a) :
    let D := detAbs850 a b c d
    orderOf ((2:ZMod q)^2) = D / Nat.gcd b d ∧
    orderOf ((p:ZMod q)^2) = D / Nat.gcd a c := by
  obtain ⟨hD,_,_,hev⟩ := inverseLattice85 H hca
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,htu,hx,hy⟩ := H
  obtain ⟨_,hab,_⟩ := positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho htu hx hy
  obtain ⟨hg1,hg2⟩ := factor85 (c:=c) (d:=d) hab
  dsimp only
  rw [←hg1,←hg2]
  constructor
  · apply extract85 _ hD
    intro n
    rw [pow_right_comm]
    simpa [detAbs850] using hev n 0
  · apply extract85 _ hD
    intro n
    rw [pow_right_comm]
    simpa [detAbs850] using hev 0 n


private theorem firstRow85 {q z : ℕ} (hq : q.Prime) (h11 : 11≤q)
    (hz : z+1=3*q) (s E : ℕ) :
    (((z:ZMod (q^(s+1)))^2)^E=1 ↔ q^s ∣ E) := by
  letI : Fact q.Prime := ⟨hq⟩
  have hb : 1<z^2 := Nat.one_lt_pow (by decide) (by omega)
  have he : z^2-1=3*q*(z-1) := by
    have H := congrArg (fun n => n*(z-1)) hz
    dsimp only at H
    rw [←H,Nat.mul_sub,add_mul,mul_one,one_mul,←pow_two]
    omega
  have hd : q ∣ z^2-1 := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hn : ¬q ∣ z^2 := by
    intro h
    have := Nat.dvd_sub h hd
    rw [Nat.sub_sub_self hb.le] at this
    exact hq.not_dvd_one this
  have hm : ¬q ∣ z-1 := by
    intro h
    have hh := Nat.dvd_sub (dvd_mul_left q 3) h
    rw [show 3*q-(z-1)=2 by omega] at hh
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) hh
  have hval : padicValNat q (z^2-1)=1 := by
    rw [he,padicValNat.mul (by omega) (by omega),padicValNat.mul (by decide) hq.ne_zero,
      padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3<q)),
      padicValNat.self hq.one_lt,padicValNat.eq_zero_of_not_dvd hm]
  by_cases hE : E=0
  · simp [hE]
  have hbig := Nat.one_lt_pow hE hb
  have hv := padicValNat.pow_sub_pow (hq.odd_of_ne_two (by omega)) hb hd hn hE
  rw [one_pow,hval] at hv
  have H := ZMod.natCast_eq_natCast_iff ((z^2)^E) 1 (q^(s+1))
  push_cast at H
  rw [H,Nat.ModEq.comm,Nat.modEq_iff_dvd' hbig.le,
      padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hbig),
      padicValNat_dvd_iff_le hE, hv]
  omega

private theorem finite85 {q x : ℕ} (hq : q.Prime) (hx : 0<x) (hlt : x<q) (s : ℕ) :
    IsOfFinOrder ((x:ZMod (q^(s+1)))^2) := by
  have hc := hq.coprime_pow_of_not_dvd (m:=s+1) (Nat.not_dvd_of_pos_of_lt hx hlt)
  apply IsOfFinOrder.pow
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨_,Nat.totient_pos.mpr (pow_pos hq.pos (s+1)),?_⟩
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hc)
  push_cast at h
  exact h

private theorem below85 {q : ℕ} (x s : ℕ) :
    orderOf ((x:ZMod q)^2) ∣ orderOf ((x:ZMod (q^(s+1)))^2) := by
  let f := ZMod.castHom (dvd_pow_self q (show s+1≠0 by omega)) (ZMod q)
  have H := orderOf_map_dvd f.toMonoidHom ((x:ZMod (q^(s+1)))^2)
  simpa only [RingHom.toMonoidHom_eq_coe,MonoidHom.coe_coe,map_pow,map_natCast] using H

/-- For levels q, q² and q³, the exact relation changes orientation.
    The second row (c,d) remains primitive at all three levels. -/
theorem liftLattice85 {p q a b c d t r : ℕ}
    (H : (p,q,a,b,c,d,t,3,r) ∈ Family850)
    (htp : t < 2*p) (hh : 3^t ≤ q^2)
    (s : ℕ) (hs : s≤2) :
    let D := detAbs850 a b c d
    Nat.lcm (orderOf ((2:ZMod (q^(s+1)))^2)) (orderOf ((p:ZMod (q^(s+1)))^2)) = D*q^s ∧
    ∀ i j : ℕ, ((2:ZMod (q^(s+1)))^i*p^j)^2=1 ↔ D*q^s ∣ detAbs850 c d i j := by
  obtain ⟨hD,_,heq,_⟩ := periodLattice85 H htp hh
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,htu,hx,hy⟩ := H
  obtain ⟨hr1,_,hcd,_,_,_,_,_,hpq,_⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho htu hx hy
  rw [hr1,pow_one] at hx
  have hpq' : p<q := by
    have hh' := Nat.pow_le_pow_right hp.pos (show 1 ≤ b by omega)
    rw [pow_one] at hh'
    exact hh'.trans_lt (bridge_q h5 ha hx)
  let N := q^(s+1)
  let X := (2:ZMod N)^2
  let Y := (p:ZMod N)^2
  let L := Nat.lcm (orderOf X) (orderOf Y)
  let D := detAbs850 a b c d
  have hdiv : D ∣ L := by
    unfold D
    rw [←heq]
    have h2 := below85 (q:=q) 2 s
    rw [Nat.cast_ofNat,Nat.cast_ofNat] at h2
    exact Nat.lcm_dvd (h2.trans (Nat.dvd_lcm_left _ _))
      ((below85 (q:=q) p s).trans (Nat.dvd_lcm_right _ _))
  have hoX : IsOfFinOrder X := by
    simpa [N,X] using finite85 hq (by decide : 0<2) (by omega) s
  have hoY : IsOfFinOrder Y := finite85 hq hp.pos hpq' s
  have sq (i j : ℕ) : ((2 : ZMod N)^i*p^j)^2=X^i*Y^j := by
    unfold X Y
    rw [mul_pow,pow_right_comm (2:ZMod N),pow_right_comm (p:ZMod N)]
  have heY : X^c*Y^d=1 := by
    have hh' := (ZMod.natCast_eq_natCast_iff _ _ N).mpr (Nat.modEq_zero_iff_dvd.mpr
      (show N ∣ 2^c*p^d+1 by
        rw [hy]
        exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow q (show s+1≤3 by omega)) _))
    push_cast at hh'
    rw [←sq,eq_neg_of_add_eq_zero_left hh']
    norm_num
  have key (n : ℕ) : L ∣ D*n ↔ q^s ∣ n := by
    have hprod : detAbs850 c d (a*n) (b*n) = D*n := by
      unfold D detAbs850
      rw [add_mul,Nat.sub_mul,Nat.sub_mul,
        ←mul_assoc d a n,←mul_assoc c b n,mul_comm d a,mul_comm c b,add_comm]
    have hv := firstRow85 hq h11 hx s n
    push_cast at hv
    change L ∣ D*n ↔ _
    rw [←hprod]
    change Nat.lcm (orderOf X) (orderOf Y) ∣ _ ↔ _
    rw [←common85 hoX hoY hcd heY, pow_mul,pow_mul,←mul_pow,←sq]
    exact hv
  have hl : L = D*q^s := by
    apply Nat.dvd_antisymm ((key _).mpr (dvd_refl _))
    obtain ⟨k,hk⟩ := hdiv
    exact hk.symm ▸ (Nat.mul_dvd_mul (dvd_refl D) ((key k).mp (dvd_of_eq hk)))
  refine ⟨hl,?_⟩
  intro i j
  change ((2:ZMod N)^i*p^j)^2=1 ↔ D*q^s ∣ _
  rw [sq,←hl]
  exact common85 hoX hoY hcd heY

/-- No analytic or computational inputs beyond the family hypotheses
    are required as arguments for the inverse cubic result. -/
theorem inverseLift85 {p q a b c d t r : ℕ}
    (H : (p,q,a,b,c,d,t,3,r) ∈ Family850) (hca : c<a)
    (s : ℕ) (hs : s≤2) :
    let D := detAbs850 a b c d
    Nat.lcm (orderOf ((2:ZMod (q^(s+1)))^2)) (orderOf ((p:ZMod (q^(s+1)))^2)) = D*q^s ∧
    ∀ i j : ℕ, ((2:ZMod (q^(s+1)))^i*p^j)^2=1 ↔ D*q^s ∣ detAbs850 c d i j := by
  obtain ⟨htp,hh⟩ := inverseHeights85 H hca
  exact liftLattice85 H htp hh s hs

/-- All short signed relations modulo q³ are multiples of (c,d).
    The allowed size concerns the cross-products, not just i and j. -/
theorem shortRelations85 {p q a b c d t r i j : ℕ}
    (H : (p,q,a,b,c,d,t,3,r) ∈ Family850) (hca : c<a)
    (hsize : max (d*i) (c*j) < detAbs850 a b c d * q^2) :
    ((2:ZMod (q^3))^i*p^j)^2=1 ↔ ∃ k : ℕ, i=c*k ∧ j=d*k := by
  rw [(inverseLift85 H hca 2 (by decide)).2 i j]
  constructor
  · intro hdv
    have hz : d*i=c*j := by
      by_contra hn
      have hh := Nat.le_of_dvd (show 0<detAbs850 c d i j by unfold detAbs850; omega) hdv
      unfold detAbs850 at hh hsize
      omega
    obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,htu,hx,hy⟩ := H
    obtain ⟨_,_,hcd,_⟩ := positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho htu hx hy
    obtain ⟨k,hk⟩ := hcd.dvd_of_dvd_mul_left (show c∣d*i by rw [hz]; exact dvd_mul_right _ _)
    refine ⟨k,hk,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0<c by omega)
    rw [←hz,hk]
    ring
  · rintro ⟨k,rfl,rfl⟩
    unfold detAbs850
    rw [show d*(c*k)=c*(d*k) by ring,Nat.sub_self,zero_add]
    exact dvd_zero _

end Stage85
#print axioms Stage85.periodLattice85
#print axioms Stage85.liftLattice85
#print axioms Stage85.inverseHeights85
#print axioms Stage85.inverseLattice85
#print axioms Stage85.axisOrders85
#print axioms Stage85.inverseLift85
#print axioms Stage85.shortRelations85
