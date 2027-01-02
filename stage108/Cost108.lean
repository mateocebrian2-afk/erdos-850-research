import Cofactor108

/-! A rank-free escape test. D can be any cofactor making the shifted
step divide the scaled endpoint product. -/
namespace Stage108
open Stage95 Stage98 Stage106 Stage107
set_option maxHeartbeats 2300000

theorem cost108 {x y t D : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hD : 0<D) (hdiv : t+1∣D*((y/x)*((y+2)/(x+2))))
    (h : (x+1)^3∣2*(y+1)) :
    (x+1)^2<2*D*(x+3) ∧ (3∣x+1 ∨ ¬3∣t+1 → (x+1)^2<2*D) := by
  have hx6 : 6≤x := (six106 hx hxy hs (by decide : 0≤2)).trans (Nat.gcd_le_left _ hx)
  obtain ⟨G,U,V,Z,hg,hE,hH,hcop,_,_,hc,_,_,_,_⟩ := compressEdge108 hx hxy hs hd ht
  obtain ⟨p,r,l,hp,hr,_,hpr,_,_,ha,hb,hpl⟩ := thirdStepFixed107 hx hxy hs hd ht
  have hm := (denominator106 hx hxy).mp hd
  have hpy := ha.trans (Nat.div_dvd_of_dvd (show x∣y from hm 0 (by decide)))
  have hry := hb.trans (Nat.div_dvd_of_dvd (hm 2 (by decide)))
  have hpx : p∣x := (hs 0 (by decide) p hp).mpr hpy
  have hrx := (hs 2 (by decide) r hr).mpr hry
  have hgd : p*r∣G := by
    rw [hg]
    exact Nat.dvd_gcd ((dvd_mul_right _ _).trans hpl) (mul_dvd_mul hpx hrx)
  have hg6 : 6≤G := by
    have hg0 : 0<G := Nat.pos_of_mul_pos_right (b:=U) (by rw [←hE];omega)
    apply le_trans _ (Nat.le_of_dvd hg0 hgd)
    rcases lt_or_gt_of_ne hpr with hh|hh
    · exact Nat.mul_le_mul hp.two_le (show 3≤r by have := hp.two_le;omega)
    rw [mul_comm]
    exact Nat.mul_le_mul hr.two_le (show 3≤p by have := hr.two_le;omega)
  have hh : (x+1)^2∣2*((y+1)/(x+1)) := by
    apply Nat.dvd_of_mul_dvd_mul_left (show 0<x+1 by omega)
    rw [←pow_succ',mul_left_comm,Nat.mul_div_cancel' (hm 1 (by decide))]
    exact h
  have hup : 0<U := Nat.pos_of_mul_pos_left (a:=G) (by rw [←hE];omega)
  have hbig := Nat.le_of_dvd (by omega : 0<U+3*V) ((hc _ (dvd_refl _)).mp hh)
  obtain ⟨A,C,_,_,_,ha,hb,hea,heb,hsA,hsC⟩ := rowsSymbol107 hx hxy hs hm ht
  have ha' : y/x=A := by rw [ha,Nat.mul_div_cancel_left _ hx]
  have hc' : (y+2)/(x+2)=C := by rw [hb,Nat.mul_div_cancel_left _ (by omega : 0<x+2)]
  rw [ha',hc'] at hdiv
  have hs' (l : ℕ) (hl : l.Prime) (hlac : l∣A*C) : l∣G := by
    rw [hg]
    rcases hl.dvd_mul.mp hlac with h|h
    · obtain ⟨hlx,hle⟩ := hsA l hl h
      exact Nat.dvd_gcd hle (dvd_mul_of_dvd_left hlx _)
    obtain ⟨hlx,hle⟩ := hsC l hl h
    exact Nat.dvd_gcd hle (dvd_mul_of_dvd_right hlx _)
  obtain ⟨hcost,hcost'⟩ := residual108 hx6 hg6 hup hD hE hH hcop hea heb hs' hdiv
  have hh' : (x+1)^2<2*U := by nlinarith [Nat.mul_le_mul_right V hg6]
  exact ⟨by linarith only [hh',hcost],fun h' => by linarith only [hh',hcost' h']⟩

theorem newPrimeCost108 {x y t D : ℕ} (hx : 0<x) (hxy : x<y)
    (ht : 2*(y-x)=t*block95 x) (hc : (x+1)^3∣2*(y+1))
    (hD : 0<D) (hdiv : t+1∣D*((y/x)*((y+2)/(x+2))))
    (hsmall : 2*D*(x+3)≤(x+1)^2 ∨ ((3∣x+1 ∨ ¬3∣t+1) ∧ 2*D≤(x+1)^2)) :
    ∃ i p : ℕ, i≤2 ∧ p.Prime ∧ p∣(y+i)/(x+i) ∧ p∣y+i ∧ ¬p∣block95 x := by
  obtain ⟨h0,h2⟩ := sides108 hxy ht
  have h1 : x+1∣y+1 := by
    by_cases h : 2∣x+1
    · have h' : 2*(x+1)∣(x+1)^3 :=
        (mul_dvd_mul h (dvd_refl _)).trans (by rw [←pow_two];exact pow_dvd_pow _ (by decide))
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (h'.trans hc)
    exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).dvd_of_dvd_mul_left
      ((dvd_pow_self _ (by decide : 3≠0)).trans hc)
  have hm : monotone106 x y := by
    intro i hi
    interval_cases i
    · exact h0
    · exact h1
    exact h2
  apply outside108 hxy hm
  intro hs
  obtain ⟨h1',h2'⟩ := cost108 hx hxy hs ((denominator106 hx hxy).mpr hm) ht hD hdiv hc
  rcases hsmall with h|⟨hp,h⟩
  · exact (Nat.not_lt_of_ge h) h1'
  exact (Nat.not_lt_of_ge h) (h2' hp)
end Stage108
