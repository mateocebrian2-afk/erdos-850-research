import Order110
import SizeThree110
namespace Stage110
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109
set_option maxHeartbeats 2300000

theorem evenSize110 {q a n U Z : ℕ} (hq : 1<q) (h3 : ¬3∣q)
    (ha : 0<a) (han : 3*a<2*n) (hqa : q^a%3=1) (hU : U=3*Z^2)
    (he : q^n+1=(3*q^a+1)*U) :
    11≤q ∧ 2≤a := by
  obtain ⟨h5,hn5,ho,hq3⟩ := size109 hq h3 ha han hqa hU he
  have ha2 : 2≤a := by
    by_contra! h
    rw [show a=1 by omega,pow_one] at hqa
    omega
  refine ⟨?_,ha2⟩
  by_contra! h
  rcases (show q=5 ∨ q=8 by omega) with hq'|hq'
  · have hm : q ≡ 1 [MOD 4] := by rw [hq'];decide
    have hh := hm.pow a
    have ht := hm.pow n
    rw [one_pow] at hh ht
    unfold Nat.ModEq at hh ht
    have hd := dvd_mul_of_dvd_left (show 4∣3*q^a+1 by omega) U
    omega
  have h4 : 4∣q := by omega
  have hn4 := dvd_pow h4 (show n≠0 by omega)
  have ha4 := dvd_pow h4 ha.ne'
  have hu4 : U%4=1 := by
    have hh : (3*q^a+1)*U%4=1 := by rw [←he];omega
    rw [Nat.mul_mod,show (3*q^a+1)%4=1 by omega,one_mul,Nat.mod_mod] at hh
    exact hh
  have hz : Z^2%4=0 ∨ Z^2%4=1 := by
    rw [pow_two,Nat.mul_mod]
    rcases (show Z%4=0 ∨ Z%4=1 ∨ Z%4=2 ∨ Z%4=3 by omega) with hh|hh|hh|hh <;> rw [hh] <;> decide
  omega

theorem single110 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hX : 3∣x+1) (hk3 : 3∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) (h9 : ¬9∣K) :
    ((x+1).gcd (K^(x+1)))^2<x+1 := by
  have hev := singleEven109 hx hxy hs hd ht hred hX hk3 h9 hn
  obtain ⟨s,q,a,n,U,w,Z,hs',hq,hq3,ha,han,hK,_,hu,_,hqa,hU,he,hX'⟩ :=
    data109 hx hxy hs hd ht hred hX hk3 h9 hn
  rw [show s=1 by omega,one_mul] at he
  obtain ⟨_,_,ho,h3⟩ := size109 hq hq3 ha han hqa hU he
  obtain ⟨h11,ha2⟩ := evenSize110 hq hq3 ha han hqa hU he
  have h6 := order110 h11 hq3 ha2 (by omega : a≤n) (by rw [he];exact dvd_mul_right _ _)
  let W := (x+1).gcd (K^(x+1))
  let V := U/3^(U.factorization 3)
  have hv : ¬3∣V := Nat.not_dvd_ordCompl Nat.prime_three (by omega : U≠0)
  have heV : 3^(U.factorization 3)*V=U := Nat.ordProj_mul_ordCompl_eq_self U 3
  have hK0 : 0<K := by omega
  obtain ⟨_,hw,_,hsW,_⟩ := supportThree110 (show 0<x+1 by omega) hK0
  have hcop : W.Coprime V := by
    apply Nat.coprime_of_dvd
    intro p hp hpw hpv
    have hpk := hsW p hp hpw
    rw [hK] at hpk
    rcases hp.dvd_mul.mp hpk with h|h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
      exact hv hpv
    have hpu := hpv.trans (show V∣U by rw [←heV];exact dvd_mul_left _ _)
    apply hp.not_dvd_one
    apply (Nat.dvd_add_right (dvd_pow (hp.dvd_of_dvd_pow h) (show n≠0 by omega))).mp
    rw [he]
    exact dvd_mul_of_dvd_right hpu _
  have hw2 : W^2∣3*q^a*3^(U.factorization 3) := by
    apply (hcop.pow_left 2).dvd_of_dvd_mul_right
    rw [mul_assoc,heV,hX']
    exact pow_dvd_pow_of_dvd hw 2
  have hlt : 3^(U.factorization 3)≤(q+1)*n := by
    apply lte109 hq3 ho h3
    rw [he]
    exact dvd_mul_of_dvd_right (show 3^(U.factorization 3)∣U from ⟨V,heV.symm⟩) _
  apply lt_of_le_of_lt ((Nat.le_of_dvd (by positivity) hw2).trans (Nat.mul_le_mul_left _ hlt))
  have hq1 := Nat.le_mul_of_pos_left U (show 0<3*q^a by positivity)
  have hg := growth110 h11 ha2 h6
  rw [add_mul,one_mul] at he
  by_contra! hh
  linarith only [hg,hX',he,hq1,Nat.pow_le_pow_left hh 2]
end Stage110
