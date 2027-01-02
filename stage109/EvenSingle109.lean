import EvenBound109
import OddSingle109

/-! A pure power of 3 in the even-step equation is impossible. -/
namespace Stage109
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108
set_option maxHeartbeats 2300000

theorem noPure109 {q a n U Z : ℕ} (hq : 1<q) (h3 : ¬3∣q)
    (ha : 0<a) (han : 3*a<2*n) (hqa : q^a%3=1) (hU : U=3*Z^2)
    (hu : 1<U) (he : q^n+1=(3*q^a+1)*U) (hp : ∀ p : ℕ, p.Prime → p∣U → p=3) : False := by
  obtain ⟨k,_,hk⟩ := pureSupport98 hu hp
  obtain ⟨hq5,hn5,ho,hq3⟩ := size109 hq h3 ha han hqa hU he
  have hb : U≤(q+1)*n := by
    rw [hk]
    apply lte109 h3 ho hq3
    rw [he,←hk]
    exact dvd_mul_left _ _
  have hd : q^a∣U-1 := by
    have hh : q^a∣q^n-3*q^a*U :=
      Nat.dvd_sub (pow_dvd_pow q (show a≤n by omega)) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    rw [add_mul,one_mul] at he
    rwa [show q^n-3*q^a*U=U-1 by omega] at hh
  have hqa' := Nat.le_of_dvd (show 0<U-1 by omega) hd
  have hlt := growth109 hq5 hn5
  have := Nat.mul_le_mul (show 3*q^a+1≤3*((q+1)*n)+1 by omega) hb
  omega

theorem singleEscape109 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hX : 3∣x+1) (hk3 : 3∣K) (h9 : ¬9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ∃ p : ℕ, p.Prime ∧ p∣x+1 ∧ ¬p∣K := by
  have heven := singleEven109 hx hxy hs hd ht hred hX hk3 h9 hn
  obtain ⟨s,q,a,n,U,w,Z,hs',hq,hq3,ha,han,hK,_,hu,_,hqa,hU,he,hX'⟩ :=
    data109 hx hxy hs hd ht hred hX hk3 h9 hn
  rw [show s=1 by omega,one_mul] at he
  by_contra! h
  apply noPure109 hq hq3 ha han hqa hU hu he
  intro p hp hpu
  have hpx : p∣x+1 := hp.dvd_of_dvd_pow (show p∣(x+1)^2 by rw [←hX'];exact dvd_mul_of_dvd_right hpu _)
  have hpk := h p hp hpx
  rw [hK] at hpk
  rcases hp.dvd_mul.mp hpk with h'|h'
  · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h'
  exfalso
  apply hp.not_dvd_one
  apply (Nat.dvd_add_right (dvd_pow (hp.dvd_of_dvd_pow h') (show n≠0 by omega))).mp
  rw [he]
  exact dvd_mul_of_dvd_right hpu _
end Stage109
