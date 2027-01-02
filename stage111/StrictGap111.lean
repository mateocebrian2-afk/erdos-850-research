import CubicGap111

/-! No multiple of the step can be absorbed by the cube of the supported
part of the lower center. -/
namespace Stage111
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110
set_option maxHeartbeats 2600000


theorem strictGap111 {W M U V : ℕ} (hw : 0<W)
    (hu : 1<U) (hv : 1<V) (hprod : M=U*V) (h1 : W∣U-1) (h2 : W∣V-1)
    (hd : W^2∣M-1) : W^3≤M-1 := by
  obtain ⟨r,hr⟩ := h1
  obtain ⟨s,hs⟩ := h2
  have hr0 : 0<r := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hr;omega)
  have hs0 : 0<s := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hs;omega)
  have he : M-1=W*(r+s)+W^2*(r*s) := by
    have hu' : U=1+W*r := by omega
    have hv' : V=1+W*s := by omega
    rw [hprod,hu',hv']
    exact Nat.sub_eq_of_eq_add (by ring)
  have hd' : W∣r+s := by
    rw [he,Nat.dvd_add_left (dvd_mul_right _ _),pow_two] at hd
    exact Nat.dvd_of_mul_dvd_mul_left hw hd
  have hrw := Nat.le_of_dvd (by positivity : 0<r+s) hd'
  have hrs : W≤r*s+1 := hrw.trans (by nlinarith only [hr0,hs0])
  rw [he]
  linarith only [Nat.mul_le_mul_left (W^2) hrs,Nat.mul_le_mul_left W hrw]

theorem strictThree111 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ¬K∣((x+1).gcd K)^3 := by
  let M := (t+1)/3
  let W := (x+1).gcd K
  have hw : 0<W := Nat.gcd_pos_of_pos_left _ (by omega)
  have hm : t+1=3*M := (large108 hx hxy hs hd ht hred h3 h9 hn).1
  have h10 : 10≤M := (large108 hx hxy hs hd ht hred h3 h9 hn).2.2.1
  have hk : 0<K := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  have hlt : W^3<3*K := cubicThree111 hx hxy hs hd ht hred h3 h9 hn
  have hw3 : 3∣W := Nat.dvd_gcd h3 (by omega)
  have hd3 : 3*W^2∣W^3 := by rw [show W^3=W*W^2 by ring]; exact mul_dvd_mul_right hw3 _
  rintro ⟨d,hd'⟩
  change W^3=K*d at hd'
  have hd0 : 0<d := by
    have hh : 0<K*d := by rw [←hd'];positivity
    exact Nat.pos_of_mul_pos_left hh
  have hd2 : d<3 := Nat.lt_of_mul_lt_mul_left (by rw [←hd',mul_comm];exact hlt)
  have hKM : 3*(M-1)≤2*K := by rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  have hdM : W^2∣M-1 := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3)
    apply hd3.trans
    rcases (show d=1 ∨ d=2 by omega) with h|h
    · rw [h,mul_one] at hd'
      rw [hd']
      rcases hred with ⟨_,_⟩|⟨_,_,_⟩
      · exact ⟨2,by omega⟩
      exact dvd_of_eq (by omega)
    rw [h] at hd'
    rcases hred with ⟨_,_⟩|⟨_,_,_⟩
    · exact dvd_of_eq (by omega)
    have h2 := Nat.prime_two.dvd_of_dvd_pow (by rw [hd']; exact dvd_mul_left _ _ : 2∣W^3)
    have := h2.trans (show W∣K from Nat.gcd_dvd_right _ _)
    omega
  have hwg : W∣(x+1).gcd (M-1) :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((dvd_pow_self W (by decide : 2≠0)).trans hdM)
  obtain ⟨U,V,hu,hv,hprod,hdu,hdv,_⟩ := splitThree111 hx hxy hs hd ht hred h3 h9 hn
  have hh : W^3≤M-1 := strictGap111 hw hu hv hprod (hwg.trans hdu) (hwg.trans hdv) hdM
  have hkw : K≤W^3 := by rw [hd'];exact Nat.le_mul_of_pos_right _ hd0
  omega

end Stage111
