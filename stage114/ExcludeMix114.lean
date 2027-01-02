import SignMix114

/-! No height cutoff. A source sign at 3 and another at 5 combine
to force a failure at each endpoint when the center has valuation one. -/
namespace Stage114
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113

set_option maxHeartbeats 800000

theorem endpointMix114 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {z i : ℕ} (hxq : x+1=2^1*z) (hz : ¬2∣z) (huq : ¬2∣u)
    (hi : i=0 ∨ i=2) (h15 : 15∣u) :
    ∃ p : ℕ, p.Prime ∧ p∣x+i ∧ p∣v*(2*u+v) ∧ ¬p ≡ signMix114 p [MOD 4] := by
  obtain ⟨hd,hdn,_,hdx,_,hdv,_,hw,hm⟩ := row112 hx hxy hs hu hv hc he (i:=i) (by omega)
  have hn : ¬num112 x y i ≡ den112 x y i [MOD 4] := by
    intro h
    have h1 := h.mul_left (v/den112 x y i)
    rw [hw,Nat.div_mul_cancel hdv] at h1
    exact ((digits112 Nat.prime_two (by decide : 0<1) hxq hz huq).2.2 i hi).2 h1
  obtain ⟨p,hp,hpn,hb⟩ := transferMix114 (hd.trans hdn) hd (hm.of_dvd h15) hn
  refine ⟨p,hp,?_,?_,hb⟩
  · rcases hp.dvd_mul.mp hpn with h|h
    · exact (support112 hx hxy hs hu hv hc he (i:=i) (by omega) hp h).1
    exact h.trans hdx
  rcases hp.dvd_mul.mp hpn with h|h
  · exact dvd_mul_of_dvd_right ((support112 hx hxy hs hu hv hc he (i:=i) (by omega) hp h).2.2.2
      (by omega)) _
  exact dvd_mul_of_dvd_left (h.trans hdv) _

theorem excludeMix114 {u v m r : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v)
    (hle : v≤31*u) (h15 : 15∣u) (hD : u-v+(v-u)=4*m)
    (hm : Squarefree m)
    (hbad : ∀ p : ℕ, p.Prime → p∣v*(2*u+v) → p=r ∨ p ≡ signMix114 p [MOD 4]) :
    ¬ match113 u v := by
  have hu2 : ¬2∣u := by
    intro ht
    have hh : 2∣4*m := dvd_mul_of_dvd_left (by decide) _
    have hv2 : 2∣v := by
      rcases le_total u v with h|h
      · rw [show v=u+4*m by omega]
        exact dvd_add ht hh
      have hh' : 2∣v+4*m := by rw [show v+4*m=u by omega];exact ht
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
  rw [hD,show (4:ℕ)=2^2 by decide,Nat.factorization_mul (by decide : (2:ℕ)^2≠0) hm0,
    Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hval
  have heq : q=2 := by
    by_contra h
    have hh : ¬q∣2 := fun hd => h ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
    rw [Nat.factorization_eq_zero_of_not_dvd hh] at hval
    clear * - ha hval hmf
    omega
  subst q
  rw [Nat.Prime.factorization_self Nat.prime_two] at hval
  have heqa : a=1 := by clear * - hmf hval;omega
  subst a
  clear hval hmf
  obtain ⟨p,hp,hpx,hpv,hp'⟩ := endpointMix114 hx hxy hs hu hv hc he hxq hz hu2
    (i:=0) (Or.inl rfl) h15
  obtain ⟨l,hl,hlx,hlv,hl'⟩ := endpointMix114 hx hxy hs hu hv hc he hxq hz hu2
    (i:=2) (Or.inr rfl) h15
  have he1 := (hbad p hp hpv).resolve_right hp'
  have he2 := (hbad l hl hlv).resolve_right hl'
  rw [he2,←he1] at hlx
  have hp2 := (shared106 (by decide : 0≤2) (by decide : 2≤2) (by decide) hp hpx hlx).1
  rw [hp2] at hpx
  clear * - hxq hpx
  omega

end Stage114
