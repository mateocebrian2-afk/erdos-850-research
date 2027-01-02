import Coupled113
import Local113
import Mathlib.Data.Nat.Squarefree

/-! A class of normalized steps excluded without a bound on the height.
The sole exceptional prime is allowed to be arbitrarily large. -/
namespace Stage113
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112
set_option maxHeartbeats 500000

theorem exclude113 {u v m r : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v)
    (hle : v≤31*u) (h13 : 13∣u) (hD : u-v+(v-u)=64*m)
    (hm : Squarefree m)
    (hbad : ∀ p : ℕ, p.Prime → p∣v*(2*u+v) → p=r ∨ paired113 13 16 11 11 p) :
    ¬ match113 u v := by
  have hu2 : ¬2∣u := by
    intro ht
    have hh : 2∣64*m := dvd_mul_of_dvd_left (by decide) _
    have hv2 : 2∣v := by
      rcases le_total u v with h|h
      · rw [show v=u+64*m by omega]
        exact dvd_add ht hh
      have hh' : 2∣v+64*m := by rw [show v+64*m=u by omega];exact ht
      exact (Nat.dvd_add_left hh).mp hh'
    have h2 := Nat.dvd_gcd ht hv2
    rw [hc.gcd_eq_one] at h2
    exact Nat.prime_two.not_dvd_one h2
  rintro ⟨x,y,hx,hxy,hs,he⟩
  obtain ⟨_,hw⟩ := globalThree112 hx hxy hs hu hv hc he
  rcases hw with ⟨k,hk,hku,_⟩|⟨q,a,z,hq,ha,hval,hxq,hz,_⟩
  · have step := Nat.mul_le_mul_left u hk
    clear * - hle hku step
    omega
  have hm0 := hm.ne_zero
  have hmf := hm.natFactorization_le_one q
  rw [hD,show (64:ℕ)=2^6 by decide,Nat.factorization_mul (by decide : (2:ℕ)^6≠0) hm0,
    Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hval
  have heq : q=2 := by
    by_contra h
    have hh : ¬q∣2 := fun hd => h ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
    rw [Nat.factorization_eq_zero_of_not_dvd hh] at hval
    clear * - ha hval hmf
    omega
  subst q
  rw [Nat.Prime.factorization_self Nat.prime_two] at hval
  have heqa : a=3 := by clear * - hmf hval;omega
  subst a
  clear hval hmf
  obtain ⟨p,l,hp,hl,hpv,hlv,hpl,hp',hl'⟩ :=
    two113 hx hxy hs hu hv hc he hq (by decide : 0<3) hxq hz hu2 h13 mod13Block113
  have he1 := (hbad p hp hpv).resolve_right hp'
  have he2 := (hbad l hl hlv).resolve_right hl'
  have hx2 := (hpl (he1.trans he2.symm)).2
  clear * - hxq hx2
  omega

theorem progression113 {p j : ℕ} (hp : p.Prime) (hj : p=7273+13312*j)
    (hm : Squarefree (625+1144*j)) :
    ¬ match113 (40001+73216*j) 1 := by
  apply exclude113 (u:=40001+73216*j) (v:=1) (r:=p) (m:=625+1144*j) (by omega) (by decide)
    (Nat.coprime_one_right _) (by omega) (by omega) (by omega) hm
  intro l hl h
  rw [show 1*(2*(40001+73216*j)+1)=11*p by omega] at h
  rcases hl.dvd_mul.mp h with h|h
  · have := (Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 11)).mp h
    subst l
    exact Or.inr ⟨1,by decide,by decide⟩
  exact Or.inl ((Nat.prime_dvd_prime_iff_eq hl hp).mp h)

end Stage113
