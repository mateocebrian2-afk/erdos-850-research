import Main108
import BoundFree109

/-! A rank-independent lower bound on the cost for every central square. -/
namespace Stage109
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108
set_option maxHeartbeats 1500000

theorem costFree109 {x y t D Q : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hD : 0<D) (hdiv : t+1∣D*((y/x)*((y+2)/(x+2))))
    (hq : 2≤Q) (hqx : Q∣x+1) (hcy : (x+1)^2∣2*(y+1))
    (hqy : Q*(x+1)^2∣2*(y+1) ∨ ∃ q : ℕ, rise106 x y 1 q 6 ∧ Q=q^((x+1).factorization q)) :
    1<D ∧ Q<3*D ∧ ((3∣x+1 ∨ ¬3∣t+1) →
      x+1<9*D^2 ∨ (t=3*(x+1)+2 ∧ Q=3 ∧ 3∣x+1)) := by
  have hx6 : 6≤x := (six106 hx hxy hs (by decide : 0≤2)).trans (Nat.gcd_le_left _ hx)
  obtain ⟨G,U,V,hG,hu,_,hg,hE,hH,hc⟩ := normalizeEdge108 (t:=t) hx
  have hm := (denominator106 hx hxy).mp hd
  obtain ⟨A,C,hA,hC,_,ha,hc',h0,h2,hs0,hs2⟩ := rowsSymbol107 hx hxy hs hm ht
  obtain ⟨B,hB,hb,h1,hs1⟩ := central107 hx hxy hs hm ht
  obtain ⟨_,_,_,hb'⟩ := identityEdge108 hE hH h0 h2 h1
  have hsg (l : ℕ) (hl : l.Prime) (hlm : l∣A*C) : l∣G := by
    rw [hg]
    rcases hl.dvd_mul.mp hlm with hl'|hl'
    · obtain ⟨h0a,h0b⟩ := hs0 l hl hl'
      exact Nat.dvd_gcd h0b (dvd_mul_of_dvd_left h0a _)
    obtain ⟨h2a,h2b⟩ := hs2 l hl hl'
    exact Nat.dvd_gcd h2b (dvd_mul_of_dvd_right h2a _)
  have heA : y/x=A := by rw [ha,Nat.mul_div_cancel_left _ hx]
  have heC : (y+2)/(x+2)=C := by rw [hc',Nat.mul_div_cancel_left _ (by omega : 0<x+2)]
  rw [heA,heC] at hdiv
  have hsplit := splitFree109 hx6 hG hu hD hE hH hc h0 h2 hsg hdiv
  obtain ⟨t',_,_,_,he,hgt,_⟩ := step106 hx hxy hs hd
  have ht' : t'=t := Nat.eq_of_mul_eq_mul_right (show 0<block95 x by unfold block95;positivity)
    (he.symm.trans ht)
  subst t'
  have hB' : x+1∣2*B := by
    apply Nat.dvd_of_mul_dvd_mul_left (show 0<x+1 by omega)
    rw [←pow_two,mul_left_comm,←hb]
    exact hcy
  obtain ⟨m,hm'⟩ := (divisorCenterEdge108 hH hb' (dvd_pow_self _ (by decide : 2≠0))).mp hB'
  refine boundFree109 hx6 hgt hu hD hE hH hm' hq ?_ hqx hc hsplit
  rcases hqy with hqy|⟨q,hq',heq⟩
  · have hh : Q*(x+1)∣2*B := by
      apply Nat.dvd_of_mul_dvd_mul_right (show 0<x+1 by omega)
      rw [mul_assoc,←pow_two,mul_assoc,mul_comm B,←hb]
      exact hqy
    have hu' := (divisorCenterEdge108 hH hb' ((mul_dvd_mul hqx (dvd_refl _)).trans
      (by rw [pow_two]))).mp hh
    rw [hm',mul_comm Q] at hu'
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) hu'
  have hh := (liftCenterEdge108 (by omega : 0<B) hb hb' hq').1
  change q^(2*(x+1).factorization q) ∣ U+3*V at hh
  rw [hm'] at hh
  have hmpos : 0<m := Nat.pos_of_mul_pos_left (a:=x+1) (by rw [←hm'];omega)
  have heq' := (hq'.1.pow_dvd_iff_le_factorization (by positivity : (x+1)*m≠0)).mp hh
  rw [Nat.factorization_mul (by omega) hmpos.ne',Finsupp.add_apply] at heq'
  rw [heq]
  exact (hq'.1.pow_dvd_iff_le_factorization hmpos.ne').mpr (by omega)

end Stage109
