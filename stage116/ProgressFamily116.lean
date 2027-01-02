import JointFamily116

/-! A two-parameter system of affine forms. Only the implication for
prime values is proved here. Infinitude uses a theorem on linear forms in primes. -/
namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2400000

theorem progressionFamily116 {a b r d v u : ℕ}
    (er : r=25253+135720*(a+2*b))
    (ed : d=12541+135720*b)
    (ev : v=1039021+8459880*a+11129040*b)
    (eu : u=1841645+8459880*a+19815120*b)
    (hr : r.Prime) (hd : d.Prime) (hv : v.Prime) :
    u.Coprime v ∧ 1885∣u ∧ u-v=64*d ∧ 2*u+v=11*17*r ∧ d ≡ u [MOD 8] ∧
      ¬3∣pool114 u v ∧ coverFamily116 u v ∧ ¬match113 u v := by
  have hc : u.Coprime v := by
    apply Nat.coprime_of_dvd
    intro p hp hpu hpv
    have ep := (Nat.prime_dvd_prime_iff_eq hp hv).mp hpv
    subst p
    have h : v∣u-v := Nat.dvd_sub hpu (dvd_refl _)
    have := Nat.le_of_dvd (show 0<u-v by omega) h
    omega
  have hs : 1885∣u := by omega
  have hD : u-v+(v-u)=64*d := by omega
  have hE : 2*u+v=11*17*r := by omega
  have h3 : ¬3∣pool114 u v := by
    unfold pool114
    simp only [Nat.prime_three.dvd_mul]
    omega
  have hcov : coverFamily116 u v := by
    apply threeFamily116 (r:=r) hs
    · intro p hp hp'
      rw [hD,show 64=2^6 by decide] at hp'
      rcases hp.dvd_mul.mp hp' with h|h
      · have hh := hp.dvd_of_dvd_pow h
        have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh
        subst p
        unfold agreeFamily116
        decide
      have := (Nat.prime_dvd_prime_iff_eq hp hd).mp h
      subst p
      exact congrFamily116 (a:=12541) (by unfold Nat.ModEq; omega) (by unfold Nat.ModEq; omega)
        (by unfold agreeFamily116; decide)
    · intro p hp hp'
      have := (Nat.prime_dvd_prime_iff_eq hp hv).mp hp'
      subst p
      refine ⟨?_,?_,?_⟩ <;> exact congrFamily116 (a:=1039021)
        (by unfold Nat.ModEq; omega) (by unfold Nat.ModEq; omega) (by unfold agreeFamily116; decide)
    · intro p hp hp'
      rw [hE] at hp'
      rcases hp.dvd_mul.mp hp' with h|h
      · rcases hp.dvd_mul.mp h with h|h
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).mp h)
        exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17)).mp h))
      exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp hr).mp h))
    constructor <;> exact congrFamily116 (a:=25253)
      (by unfold Nat.ModEq; omega) (by unfold Nat.ModEq; omega) (by unfold agreeFamily116; decide)
  exact ⟨hc,hs,by omega,hE,by unfold Nat.ModEq; omega,h3,hcov,
    jointFamily116 (by omega) hv.pos hc (by omega) hcov⟩

theorem exampleFamily116 : ¬match113 1841645 1039021 :=
  (progressionFamily116 (a:=0) (b:=0) (r:=25253) (d:=12541) (v:=1039021) (u:=1841645)
    rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2.2.2

end Stage116
