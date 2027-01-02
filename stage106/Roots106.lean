import SingleEdges106
import NonzeroEdges106
namespace Stage106
open Stage98 Stage95
set_option maxHeartbeats 1500000
theorem six106 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) {i : ℕ} (hi : i≤2) :
    6≤(x+i).gcd (y+i) := by
  obtain ⟨p,q,hp,hq,hne,hpx,hqx⟩ := twoPrimes98 hx hxy hs hi
  have h := ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_gcd hpx ((hs i hi p hp).mp hpx)) (Nat.dvd_gcd hqx ((hs i hi q hq).mp hqx))
  have hh := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega : 0<x+i)) h
  rcases lt_or_gt_of_ne hne <;> nlinarith [hp.two_le,hq.two_le]

theorem modulus106 {x y : ℕ} (hxy : x<y)
    (hg : 6≤(x+1).gcd (y+1)) (h0 : x∣y) (h2 : x+2∣y+2) :
    ∃ d : ℕ, 7≤d ∧ d∣16*(x+1) ∧ d*x*(x+2)∣2*(y-x) := by
  let g := (x+1).gcd (y+1)
  have hg1 : g∣x+1 := Nat.gcd_dvd_left _ _
  rcases eq_or_lt_of_le hg with he|hl
  · have ho : Odd x := by
      have hh := dvd_trans (show 2∣g by unfold g; omega) hg1
      rw [Nat.odd_iff]
      omega
    have hc : x.Coprime (x+2) := Nat.coprime_self_add_right.mpr (Nat.coprime_two_right.mpr ho)
    have hc1 : x.Coprime g :=
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right x)).of_dvd_right hg1
    have hc2 : g.Coprime (x+2) :=
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (x+1))).of_dvd_left hg1
    have hd : g∣y-x := by
      rw [show y-x=y+1-(x+1) by omega]
      exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) hg1
    have hb : x+2∣y-x := by
      rw [show y-x=y+2-(x+2) by omega]
      exact Nat.dvd_sub h2 (dvd_refl _)
    have ht := (hc2.mul_left hc).mul_dvd_of_dvd_of_dvd
      (hc1.symm.mul_dvd_of_dvd_of_dvd hd (Nat.dvd_sub h0 (dvd_refl _))) hb
    refine ⟨2*g,by unfold g; omega,mul_dvd_mul (by decide : 2∣16) hg1,?_⟩
    rw [mul_assoc 2 g x,mul_assoc 2]
    exact mul_dvd_mul (dvd_refl _) ht
  have hm := massGap95 hxy
  rw [mass95,Nat.gcd_eq_left h0,Nat.gcd_eq_left h2,mul_comm x] at hm
  exact ⟨g,hl,dvd_mul_of_dvd_right hg1 _,hm⟩

theorem remainder106 {x y v z d : ℕ} (hxy : x<y)
    (hv : y*v=x^4) (hz : (y+2)*z=(x+2)^4) (hd : d∣16*(x+1))
    (hm : d*x*(x+2)∣2*(y-x)) :
    2*((x+2)*z) ≡ 2*(x*v+16*(x+1)) [MOD d*x*(x+2)] := by
  have h : 2*((x+2)*z)+2*(y-x)*z =
      2*(x*v+16*(x+1))+2*(y-x)*v+16*(x+1)*x*(x+2) := by
    have h1 : x+(y-x)=y := by omega
    linarith only [hv,hz,congrArg (· * z) h1,congrArg (· * v) h1]
  have h' := (dvd_mul_of_dvd_left hm z).modEq_zero_nat
  have h'' := (dvd_mul_of_dvd_left hm v).modEq_zero_nat
  have h3 := (mul_dvd_mul (mul_dvd_mul hd (dvd_refl x)) (dvd_refl (x+2))).modEq_zero_nat
  have h4 := h'.add_left (2*((x+2)*z))
  rw [h,add_zero] at h4
  exact h4.symm.trans (by simpa using ((h''.add_left (2*(x*v+16*(x+1)))).add h3))
end Stage106
