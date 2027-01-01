import FlipOrder99
import FlipRoot99
import DetNormal99

/-! The even branch of the joint exponent forces large powers of two. -/
namespace Stage99
open Stage98
set_option maxHeartbeats 1500000

private theorem clash {X Y : ℕ} (hx : 0<X) (hy : 0<Y) (hne : X≠Y)
    (hs : ∀ i : ℕ, i≤2 → same98 (X+i) (Y+i)) :
    ¬IsSquare (X*Y*((X+2)*(Y+2))) := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact Stage96.distinctClasses96 hx h
      (fun i hi p hp => (hs i hi p hp).mpr) 0 2 (by decide) (by decide)
  rw [mul_comm X Y,mul_comm (X+2) (Y+2)]
  exact Stage96.distinctClasses96 hy h
    (fun i hi p hp => (hs i hi p hp).mp) 0 2 (by decide) (by decide)

private theorem sameParity {i j : ℕ} (he : 2∣diffFlip99 i j) :
    i%2=j%2 := by unfold diffFlip99 at he; omega

theorem flipParity99 {X Y A B a b c d u v : ℕ}
    (hA : Odd A) (hB : Odd B) (hc : 0<c) (hu : 0<u) (hcd : Nat.Coprime c d)
    (ex : X=2*A^a) (ey : Y=2^(u+1)*A^b) (ex2 : X+2=2^(v+1)*B^c) (ey2 : Y+2=2*B^d)
    (hs : ∀ i : ℕ, i≤2 → same98 (X+i) (Y+i))
    (hg : 2∣flipIndex99 a b c d u v) :
    Even u ∧ Odd v ∧ Even c ∧ Odd d ∧ 5≤v ∧
      ∀ h : ℕ, Even h → h∣v+1 → h∣c → 3*h≤v+1 := by
  obtain ⟨_,ha,hb,hb4,_,_⟩ := normalSigns99 hA hB hu hcd ex ey ex2 ey2 hs
  have ha2 := Nat.odd_iff.mp ha
  have hb2 := Nat.odd_iff.mp hb
  unfold flipIndex99 at hg
  have h1 := sameParity (hg.trans (Nat.gcd_dvd_left _ _))
  have h2 := sameParity (hg.trans (Nat.gcd_dvd_right _ _))
  rw [Nat.mul_mod,ha2,hb2,mul_one,Nat.mod_mod] at h1
  rw [Nat.mul_mod] at h2
  have hd2 : d%2=1 := by
    by_contra hn
    rw [show d%2=0 by omega,mul_zero] at h2
    have H := Nat.dvd_gcd (by omega : 2∣c) (by omega : 2∣d)
    rw [hcd.gcd_eq_one] at H
    omega
  rw [hd2,mul_one,Nat.mod_mod] at h2
  have hv : v%2=1 := by
    by_contra hn
    have hx : 0<X := by rw [ex]; exact Nat.mul_pos (by decide) hA.pow.pos
    have hy : 0<Y := by rw [ey]; exact Nat.mul_pos (by positivity) hA.pow.pos
    have hne : X≠Y := by
      have h4 : 4∣Y := by
        rw [ey]
        exact dvd_mul_of_dvd_left (show 2^2 ∣ 2^(u+1) from pow_dvd_pow _ (by omega)) _
      have := Nat.odd_iff.mp (hA.pow (n:=a))
      omega
    apply clash hx hy hne hs
    have hsq : X*Y*((X+2)*(Y+2))=2^(u+v+4)*A^(a+b)*B^(c+d) := by
      rw [ex2,ey2,ex,ey,pow_succ,pow_succ,pow_add 2 _ 4,pow_add,pow_add,pow_add]
      ring
    rw [hsq]
    exact (((Nat.even_iff.mpr (by omega : (u+v+4)%2=0)).isSquare_pow _).mul
      ((Nat.even_iff.mpr (by omega : (a+b)%2=0)).isSquare_pow _)).mul
      ((Nat.even_iff.mpr (by omega : (c+d)%2=0)).isSquare_pow _)
  have hr (h : ℕ) (hh : Even h) (hd : h∣v+1) (he : h∣c) : 3*h≤v+1 := by
    apply flipRoot99 (d:=d) hb4 hc hh hd he
    rw [←ex2,←ey2,show X+2-1=X+1 by omega,show Y+2-1=Y+1 by omega]
    exact hs 1 (by decide)
  have := hr 2 (by decide) (by omega) (by omega)
  exact ⟨Nat.even_iff.mpr (by omega),Nat.odd_iff.mpr hv,Nat.even_iff.mpr (by omega),
    Nat.odd_iff.mpr hd2,by omega,hr⟩

end Stage99
