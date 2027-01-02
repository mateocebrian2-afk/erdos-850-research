import Shape109
namespace Stage109
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108
set_option maxHeartbeats 2300000

theorem square109 {X q a n s : ℕ} (hq : 1<q) (hn : 0<n) (hq3 : ¬3∣q)
    (hc : Nat.Coprime (3*q^a) (3*q^a+s))
    (he : 3*q^a*(s*q^n+1)=(3*q^a+s)*X^2) :
    ∃ U w Z : ℕ, 1<U ∧ q^a=w^2 ∧ q^a%3=1 ∧ U=3*Z^2 ∧
      s*q^n+1=(3*q^a+s)*U ∧ 3*q^a*U=X^2 := by
  obtain ⟨U,hu⟩ : 3*q^a+s∣s*q^n+1 :=
    hc.symm.dvd_of_dvd_mul_left (by rw [he];exact dvd_mul_right _ _)
  have hu0 : 0<U := Nat.pos_of_mul_pos_left (a:=3*q^a+s) (by omega)
  have heq : 3*q^a*U=X^2 := by
    apply Nat.mul_left_cancel (show 0<3*q^a+s by positivity)
    rw [mul_left_comm,←hu,he]
  have h3 : ¬3∣q^a := fun h => hq3 (Nat.prime_three.dvd_of_dvd_pow h)
  have hcu : Nat.Coprime (q^a) (3*U) := by
    apply Nat.coprime_of_dvd
    intro p hp hpk hpu
    rcases hp.dvd_mul.mp hpu with h|h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
      exact h3 hpk
    have hpq := hp.dvd_of_dvd_pow hpk
    apply hp.not_dvd_one
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_pow hpq hn.ne') s)).mp
    rw [hu]
    exact dvd_mul_of_dvd_right h _
  obtain ⟨w,v,hw,hv,_⟩ := splitSquares96 (show 0<q^a by positivity) (show 0<3*U by positivity)
    (show IsSquare (q^a*(3*U)) from ⟨X,by rw [←pow_two,←heq];ring⟩)
  rw [hcu.gcd_eq_one,one_mul] at hw hv
  obtain ⟨Z,hZ⟩ := Nat.prime_three.dvd_of_dvd_pow (show 3∣v^2 by rw [←hv];exact dvd_mul_right _ _)
  have heU : U=3*Z^2 := by
    apply Nat.mul_left_cancel (by decide : 0<3)
    rw [hv,hZ];ring
  have hr : q^a%3=0 ∨ q^a%3=1 := by
    rw [hw,pow_two,Nat.mul_mod]
    rcases (show w%3=0 ∨ w%3=1 ∨ w%3=2 by omega) with hh|hh|hh <;> rw [hh] <;> decide
  exact ⟨U,w,Z,by omega,hw,by omega,heU,hu,heq⟩

theorem data109 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (hX : 3∣x+1) (hk3 : 3∣K) (h9 : ¬9∣K)
    (hn : ¬freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J) :
    ∃ s q a n U w Z : ℕ, ((t=2*J ∧ s=1) ∨ (¬2∣t ∧ s=2)) ∧ 1<q ∧ ¬3∣q ∧
      0<a ∧ 3*a<2*n ∧ K=3*q^a ∧ (y+1)/(x+1)=3*q^(a+n) ∧
      1<U ∧ q^a=w^2 ∧ q^a%3=1 ∧ U=3*Z^2 ∧ s*q^n+1=(3*q^a+s)*U ∧
      3*q^a*U=(x+1)^2 := by
  obtain ⟨q,a,c,hq,ha,hac,hq3,hK,hB,hac'⟩ := shape109 hx hxy hs hd ht hred hX hk3 h9 hn
  obtain ⟨B,hb,hb',he,_⟩ := central107 hx hxy hs ((denominator106 hx hxy).mp hd) ht
  rw [hb',Nat.mul_div_cancel_left _ (by omega : 0<x+1)] at hB
  obtain ⟨s,hpar,hJ,hE⟩ : ∃ s : ℕ, ((t=2*J ∧ s=1) ∨ (¬2∣t ∧ s=2)) ∧ J=K+s ∧
      s*B+K=(K+s)*(x+1)^2 := by
    rcases hred with ⟨h,h'⟩|⟨h0,h,h'⟩
    · rw [h,h'] at he
      exact ⟨1,Or.inl ⟨h,rfl⟩,h',by linarith only [he]⟩
    rw [h,h'] at he
    exact ⟨2,Or.inr ⟨h0,rfl⟩,h',by omega⟩
  have hc := (privatePrime107 hx hxy hs hd ht hred).2.2.1
  rw [hJ,hK] at hc
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hac.le
  rw [hK,hB,pow_add] at hE
  have he' : 3*q^a*(s*q^n+1)=(3*q^a+s)*(x+1)^2 := by rw [←hE];ring
  obtain ⟨U,w,Z,hh⟩ := square109 hq (by omega : 0<n) hq3 hc he'
  exact ⟨s,q,a,n,U,w,Z,hpar,hq,hq3,ha,by omega,hK,by rw [hb',Nat.mul_div_cancel_left _ (by omega : 0<x+1),hB],hh⟩
end Stage109
