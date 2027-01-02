import CompressEdge108
import ExternalFixed107

/-! If the endpoint shift divides AC, the central cubic divisibility fails. -/
namespace Stage108
open Stage95 Stage98 Stage106 Stage107
set_option maxHeartbeats 2300000

theorem smallEdge108 {x U V G n : ℕ} (hx : 6≤x) (hg : 6≤G)
    (hu : U=3^n) (hd : U∣(x-1)*(x+3)) (hH : x*(x+2)=G*V) :
    U≤x+3 ∧ U+3*V<(x+1)^2 := by
  have hh : U≤x+3 := by
    rw [hu] at hd ⊢
    by_cases h : 3∣x-1
    · have h3 := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬3∣x+3)
      exact (Nat.le_of_dvd (show 0<x-1 by omega)
        ((h3.pow_left n).dvd_of_dvd_mul_right hd)).trans (by omega)
    have h3 := Nat.prime_three.coprime_iff_not_dvd.mpr h
    exact Nat.le_of_dvd (by omega) ((h3.pow_left n).dvd_of_dvd_mul_left hd)
  refine ⟨hh,?_⟩
  nlinarith [Nat.mul_le_mul_right V hg]

theorem escapeEdge108 {x y t : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hdiv : t+1∣(y/x)*((y+2)/(x+2))) :
    ¬ (x+1)^3∣2*(y+1) := by
  have hx6 : 6≤x := (six106 hx hxy hs (by decide : 0≤2)).trans (Nat.gcd_le_left _ hx)
  obtain ⟨G,U,V,Z,hg,hE,hH,_,_,_,hc,_,_,hu,_⟩ := compressEdge108 hx hxy hs hd ht
  obtain ⟨hU,n,hn⟩ := hu hdiv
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
  have hsmall := (smallEdge108 hx6 hg6 hn hU hH).2
  intro h
  have hh : (x+1)^2∣2*((y+1)/(x+1)) := by
    apply Nat.dvd_of_mul_dvd_mul_left (show 0<x+1 by omega)
    rw [←pow_succ',mul_left_comm,Nat.mul_div_cancel' (hm 1 (by decide))]
    exact h
  have hup : 0<U := Nat.pos_of_mul_pos_left (a:=G) (by rw [←hE];omega)
  exact (not_le_of_gt hsmall) (Nat.le_of_dvd (by omega) ((hc _ (dvd_refl _)).mp hh))

end Stage108
