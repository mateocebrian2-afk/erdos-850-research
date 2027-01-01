import TriangleDegree78

namespace Stage78
open Real Cubic850 Stage70 Stage75
set_option maxHeartbeats 2600000

/-- Choose the sign giving the principal p-adic residue without reducing
    the precision on the joint cubic equation. -/
theorem setupSign78 (p b c d Y Z : ℕ)
    (hp : p.Prime) (hp5 : 5≤p) (hd : b≤d)
    (hZp : ¬p∣Z) (hY : (p:ℤ)^b ∣ (Y:ℤ)-1)
    (hz27 : 27 ∣ Z) (hE : Z^2*Y^3=1+2^c*p^d) :
    ∃ z : ℤ, (p:ℤ)^b ∣ z-1 ∧ (p:ℤ)^d ∣ (Y:ℤ)^3*z^2-1 ∧
      (27:ℤ) ∣ z ∧ |(z:ℝ)| = (Z:ℝ) := by
  have he : (Z:ℤ)^2*(Y:ℤ)^3=1+2^c*(p:ℤ)^d := by exact_mod_cast hE
  have hP : (p:ℤ)^b ∣ (Y:ℤ)^3*1^2-1^2 := by
    have H := (Int.modEq_iff_dvd.mpr hY).pow 3
    rw [one_pow] at H
    rw [one_pow,mul_one]
    exact Int.modEq_iff_dvd.mp H
  obtain ⟨eps,hes,hs⟩ := sign75 p b d c ((p:ℤ)^b) ((Y:ℤ)^3) 1 1 Z hp (by omega)
    hd (by exact_mod_cast hp.not_dvd_one) (by exact_mod_cast hZp) (dvd_refl _) hP he
  rw [one_mul,mul_one] at hs
  let z := eps*(Z:ℤ)
  have hz : (p:ℤ)^b ∣ z-1 := by
    unfold z
    rcases hes with rfl|rfl
    · simpa using hs
    · rw [show -1*(Z:ℤ)-1 = -((Z:ℤ) - -1) by ring]
      exact dvd_neg.mpr hs
  have he' : (p:ℤ)^d ∣ (Y:ℤ)^3*z^2-1 := by
    rw [show z^2=(Z:ℤ)^2 by unfold z; rcases hes with rfl|rfl <;> ring,
      mul_comm ((Y:ℤ)^3),he,add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (dvd_refl _) _
  refine ⟨z,hz,he',dvd_mul_of_dvd_right (by exact_mod_cast hz27) _,?_⟩
  unfold z
  rcases hes with rfl|rfl <;> simp

/-- Normalize the candidate heights by d log(p)/95. This gives a
    single region for the auxiliary polynomial estimates. -/
theorem setup78 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu3 : u=3) (hd : 6*d ≤ 95*b) :
    ∃ y z : ℤ, (p:ℤ)^b ∣ y-1 ∧ (p:ℤ)^b ∣ z-1 ∧ (p:ℤ)^d ∣ y^3*z^2-1 ∧
      (3:ℤ) ∣ y ∧ (27:ℤ) ∣ z ∧ 0 < |(y:ℝ)| ∧ 0 < |(z:ℝ)| ∧
      10.05*((d:ℝ)*log p/95) ≤ log |(y:ℝ)| ∧
      6*((d:ℝ)*log p/95) ≤ log |(z:ℝ)| ∧
      3*log |(y:ℝ)|+1.96*log |(z:ℝ)| ≤ 95.033*((d:ℝ)*log p/95) ∧ 65≤d := by
  have hdeg := triangleDegree78 h hpmin hca hu3
  have hscale := hd
  clear hd
  have ha' := Stage77.inverse77 h hpmin hca (by omega)
  have hc' := absorption78 h hpmin hca
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  have hb6 := Nat.le_of_dvd hb h6
  obtain ⟨_,hbd,_⟩ := extremosFuertes21 hp hq h5 h11 ha hc h6 hb hd hr hu ho ht hx hy hca
  have hbd' : b ≤ d := by rw [add_mul] at hbd; omega
  obtain ⟨_,_,_,_,_,hto,_,hT76,_⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho ht hx hy
  obtain ⟨hr1,_,_,_,_,_,_,_,_,_,_,_,_,hhalf⟩ :=
    algebraic_reduction hp hq h5 h11 ha hc h6 hb (by omega) hr (by omega) hu ho hx hy
  rw [min_eq_left hbd',Nat.sub_eq_zero_of_le (by omega : u≤t),Nat.add_zero] at hhalf
  rw [hr1,pow_one] at hx
  have hp0 : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hpl := log_pos (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
  let Y : ℝ := 2^a*(p:ℝ)^b+1
  let C : ℝ := 3^(t-u)
  have hy0 : 0<Y := by unfold Y; positivity
  have hC : 0<C := by unfold C; positivity
  have hY : 67*(b:ℝ)*log p < 40*log Y := by
    have H := log_lt_log (by positivity : 0<(p:ℝ)^(27*b))
      (show (p:ℝ)^(27*b)<(2^a)^40 by exact_mod_cast ha')
    rw [Real.log_pow,Real.log_pow] at H
    push_cast at H
    have hy' := log_lt_log (by positivity : 0<(2:ℝ)^a*(p:ℝ)^b)
      (show (2:ℝ)^a*(p:ℝ)^b<Y by unfold Y; linarith)
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow (p:ℝ)] at hy'
    linarith only [H,hy']
  have h2 : log 2 ≤ log p/49 := by
    have H := log_le_log (by positivity : 0<(2:ℝ)^49)
      (show (2:ℝ)^49 ≤ p by exact_mod_cast (show (2:ℕ)^49≤p by omega))
    rw [Real.log_pow] at H
    push_cast at H
    linarith only [H]
  have hD : 0.98*log C+(u:ℝ)*log Y < (d:ℝ)*log p + log p/49 := by
    have hNat : 3^(t-u)*(2^a*p^b+1)^u < 2*(2^c*p^d) := by
      rw [hx,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel (by omega : u≤t),←hy]
      have hB : 1<(2:ℕ)^c*p^d := one_lt_mul_of_lt_of_le
        (Nat.one_lt_pow (by omega) (by decide)) (by have := hp.pos; exact Nat.one_le_pow _ _ this)
      omega
    have H := log_lt_log (by positivity : 0<C*Y^u)
      (show C*Y^u < 2*(2^c*(p:ℝ)^d) by unfold C Y; exact_mod_cast hNat)
    rw [Real.log_mul hC.ne' (by positivity),Real.log_pow,Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at H
    have E : log C=((t-u:ℕ):ℝ)*log 3 := Real.log_pow _ _
    linarith only [hc',h2,H,E]
  let Z : ℝ := 3^((t-u)/2)
  have hz0 : 0<Z := by unfold Z; positivity
  have hZ : (b:ℝ)*log p ≤ log Z := by
    rw [←Real.log_pow]
    exact log_le_log (by positivity) (show (p:ℝ)^b≤Z by unfold Z; exact_mod_cast hhalf.le)
  have heven : Even (t-u) := by
    rcases hto with ⟨m,hm⟩
    rcases ho with ⟨n,hn⟩
    exact ⟨m-n,by omega⟩
  have hCeq : log C = 2*log Z := by
    have hC2 : C=Z^2 := by
      unfold Z C
      rw [←pow_mul,Nat.div_mul_cancel (even_iff_two_dvd.mp heven)]
    rw [hC2,Real.log_pow]; norm_num
  have hD' : 1.96*log Z+3*log Y < (d:ℝ)*log p + log p/49 := by
    rw [hu3, hCeq] at hD
    push_cast at hD
    linarith only [hD]
  let YN := 2^a*p^b+1
  let ZN := 3^((t-u)/2)
  have heq : ZN^2*YN^3=1+2^c*p^d := by
    have H := shifted70 p q a b c d t u (by omega) hx hy
    have hT : 3^(t-u)=ZN^2 := by
      unfold ZN
      rw [←pow_mul,Nat.div_mul_cancel (even_iff_two_dvd.mp heven)]
    rw [hT,show 1+p^b*2^a=YN by unfold YN; ring] at H
    simpa only [hu3] using H
  have hZp : ¬p∣ZN := fun hh =>
    Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<p) (hp.dvd_of_dvd_pow hh)
  have hZ27 : 27 ∣ ZN := by
    exact pow_dvd_pow 3 (show 3≤(t-u)/2 by omega)
  have hYY : (p:ℤ)^b ∣ (YN:ℤ)-1 := by
    unfold YN
    push_cast
    rw [add_sub_cancel_right]
    exact dvd_mul_left _ _
  have hY3 : (3:ℤ) ∣ (YN:ℤ) := by
    exact_mod_cast (show 3 ∣ YN from ⟨q,hx⟩)
  obtain ⟨z,hz,he,h27,hzabs⟩ := setupSign78 p b c d YN ZN hp h5 hbd' hZp hYY hZ27 heq
  have hyabs : |((YN:ℤ):ℝ)|=Y := by
    unfold Y YN
    push_cast
    exact abs_of_nonneg (by positivity)
  have hzabs' : |(z:ℝ)|=Z := by rw [hzabs]; unfold Z ZN; push_cast; rfl
  have hd65 : 65≤d := by omega
  have hscale' := mul_le_mul_of_nonneg_right
    (show (6:ℝ)*d ≤ 95*b by exact_mod_cast hscale) hpl.le
  have hd65' := mul_le_mul_of_nonneg_right (show (65:ℝ)≤d by exact_mod_cast hd65) hpl.le
  refine ⟨YN,z,hYY,hz,he,hY3,h27,?_⟩
  rw [hyabs,hzabs']
  exact ⟨hy0,hz0,by linarith only [hY,hscale'],by linarith only [hZ,hscale'],
    by linarith only [hD',hd65',hpl],hd65⟩

end Stage78
#print axioms Stage78.setupSign78
#print axioms Stage78.setup78
