import Cross111

/-! A third power obstruction for the common divisor of the center and
the step. The extra power comes from the sum of two positive quotients. -/
namespace Stage111
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110
set_option maxHeartbeats 2600000


theorem cubicGap111 {W M U V : ℕ} (hw : 0<W)
    (hu : 1<U) (hv : 1<V) (hprod : M=U*V) (h1 : W∣U-1) (h2 : W∣V-1)
    (hcut : 2*W^2+1<M) (hd : W^2∣3*(M-1)) :
    2*W^3<9*(M-1) := by
  by_cases h : W≤9
  · linarith only [hcut,Nat.sub_add_cancel (by omega : 1≤M),Nat.mul_le_mul_right (W^2) h]
  obtain ⟨r,hr⟩ := h1
  obtain ⟨s,hs⟩ := h2
  have hr0 : 0<r := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hr;omega)
  have hs0 : 0<s := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hs;omega)
  have he : M-1=W*(r+s)+W^2*(r*s) := by
    have hu' : U=1+W*r := by omega
    have hv' : V=1+W*s := by omega
    rw [hprod,hu',hv']
    exact Nat.sub_eq_of_eq_add (by ring)
  have hd' : W∣3*(r+s) := by
    rw [he,mul_add,Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_right _ _) _),
      mul_left_comm 3 W,pow_two] at hd
    exact Nat.dvd_of_mul_dvd_mul_left hw hd
  have hrw := Nat.le_of_dvd (by positivity : 0<3*(r+s)) hd'
  have hrs : r+s≤r*s+1 := by nlinarith only [hr0,hs0]
  have hlt : 2*W<9*(r*s) := by omega
  rw [he]
  linarith only [Nat.mul_lt_mul_of_pos_left hlt (by positivity : 0<W^2),
    show 0≤W*(r+s) by positivity]

theorem cubicThree111 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h3 : 3∣x+1) (h9 : 9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ((x+1).gcd K)^3<3*K := by
  let M := (t+1)/3
  let W := (x+1).gcd K
  have hw : 0<W := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨he,hco,_,_⟩ := shared111 hx hxy hs hd ht hred h3 h9 hn
  rw [he] at hco
  have hdw : W^2∣K := by unfold W;rw [←hco];exact Nat.gcd_dvd_right _ _
  have hm : t+1=3*M := (large108 hx hxy hs hd ht hred h3 h9 hn).1
  have hM : 3*(M-1)=2*K ∨ 3*(M-1)=K := by
    rcases hred with ⟨_,_⟩|⟨_,_,_⟩ <;> omega
  have hdM : W^2∣3*(M-1) := by
    rcases hM with h|h <;> rw [h]
    · exact dvd_mul_of_dvd_right hdw _
    exact hdw
  have hw3 : 3∣W := Nat.dvd_gcd h3 (by omega)
  have hwM : W∣M-1 := by
    have h := (mul_dvd_mul_right hw3 W).trans (show W*W∣3*(M-1) by rwa [←pow_two])
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) h
  have hwg : W∣(x+1).gcd (M-1) := Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hwM
  have hw' := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega : 0<x+1)) hwg
  obtain ⟨U,V,hu,hv,hprod,hdu,hdv,hcut⟩ := splitThree111 hx hxy hs hd ht hred h3 h9 hn
  change 2*((x+1).gcd (M-1))^2+1<M at hcut
  have hh := cubicGap111 hw hu hv hprod (hwg.trans hdu) (hwg.trans hdv)
    (by change 2*W^2+1<M;have := Nat.pow_le_pow_left hw' 2; omega) hdM
  change W^3<3*K
  omega

end Stage111
