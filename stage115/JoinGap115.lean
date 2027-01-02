import PeriodGap115

/-! The lcm identity for the order of the center and the endpoint
excess holds with no restriction at two or three. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 2300000

theorem joinGap115 {n d N B : ℕ} (hN : 0<N) (hdn : d<n)
    (hnN : n.Coprime N)
    (hp : ∀ p : ℕ, p.Prime → p∣N → p∣n-d)
    (hB : restGap115 N (n-d) = B*((restGap115 N (n-d)).gcd (2*n+d))) :
    let R := restGap115 N (n-d)
    ∃ k : ℕ, 0<k ∧ (∀ f : ℕ, n^f ≡ d^f [MOD N] ↔ k∣f) ∧
      R=Nat.lcm B k ∧ (Odd N ∨ 4∣n-d → k=R) ∧ R∣k*(n+d) := by
  intro R
  have hn : d.Coprime N := by
    apply Nat.coprime_of_dvd
    intro p hpr hpd hpN
    have hpn := dvd_add (hp p hpr hpN) hpd
    rw [Nat.sub_add_cancel hdn.le] at hpn
    exact hpr.not_dvd_one (hnN.gcd_eq_one ▸ Nat.dvd_gcd hpn hpN)
  letI : NeZero N := ⟨hN.ne'⟩
  let a := ZMod.unitOfCoprime n hnN
  let b := ZMod.unitOfCoprime d hn
  let k := orderOf (a/b)
  have he (f : ℕ) : n^f ≡ d^f [MOD N] ↔ k∣f := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow]
    have ha : (a : ZMod N)=n := ZMod.coe_unitOfCoprime _ _
    have hb : (b : ZMod N)=d := ZMod.coe_unitOfCoprime _ _
    unfold k
    rw [orderOf_dvd_iff_pow_eq_one,div_pow,div_eq_one,←ha,←hb]
    exact ⟨fun h => Units.ext (by simpa using h),fun h => by
      simpa using congrArg (fun z : (ZMod N)ˣ => (z : ZMod N)) h⟩
  have hper := periodGap115 hN hdn hnN hp
  have hk : k∣R := (he R).mp ((hper R).2.2 (dvd_refl _))
  have hk' : R∣k*(n+d) := (hper k).2.1 ((he k).mpr (dvd_refl _))
  refine ⟨k,orderOf_pos _,he,?_,?_,hk'⟩
  · have hBR : B∣R := ⟨_,hB⟩
    refine Nat.dvd_antisymm ?_ (Nat.lcm_dvd hBR hk)
    have hRc : R.Coprime n :=
      (hnN.of_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))).symm
    apply hRc.dvd_of_dvd_mul_right
    have h1 : R∣Nat.lcm B k*(2*n+d) :=
      by
        change R=B*(R.gcd (2*n+d)) at hB
        rw [hB]
        exact Nat.mul_dvd_mul (Nat.dvd_lcm_left B k) (Nat.gcd_dvd_right _ _)
    have h2 := hk'.trans (Nat.mul_dvd_mul (Nat.dvd_lcm_right B k) (dvd_refl _))
    have hh := Nat.dvd_sub h1 h2
    rwa [←Nat.mul_sub,show 2*n+d-(n+d)=n by omega] at hh
  intro h
  exact Nat.dvd_antisymm hk (((hper k).1 h).mp ((he k).mpr (dvd_refl _)))

end Stage115
