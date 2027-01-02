import PairsSharp114

/-! Three prime-power coordinates are necessary for the left row of
this allocation. Failure for every allocation follows from the sign. -/
namespace Stage114
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113
set_option maxHeartbeats 2300000

private theorem firstSharp114 {n : ℕ} (hn : 0<n)
    (hs : ∀ p : ℕ, p.Prime → p∣n → p∣7*71) (he : n ≡ T114 0 [MOD 300]) : False := by
  have h15 := (he.of_dvd (show 15∣300 by decide)).trans
    (show T114 0 ≡ 1 [MOD 15] by decide)
  have h4 : ¬n ≡ 1 [MOD 4] := fun h =>
    (show ¬T114 0 ≡ 1 [MOD 4] by decide) ((he.of_dvd (by decide)).symm.trans h)
  obtain ⟨p,hp,hpn,hbad⟩ := transferMix114 hn (by decide : 0<1) h15 h4
  rw [mul_one] at hpn
  rcases hp.dvd_mul.mp (hs p hp hpn) with h|h
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h
    subst p
    exact hbad (by decide)
  have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 71)).mp h
  subst p
  exact hbad (by decide)

theorem tripleSharp114 : (∀ i j : ℕ, ¬ 7^i*71^j ≡ T114 0 [MOD 4*3*25]) ∧
    ¬ layer114 U114 1 M114 (X114-1) := by
  constructor
  · intro i j he
    apply firstSharp114 (by positivity : 0<7^i*71^j) _ he
    intro p hp hpn
    rcases hp.dvd_mul.mp hpn with h|h
    · exact dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow h) _
    exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h) _
  intro hl
  have h := (hl.2.1 0 (by decide)).1
  obtain ⟨n,hs,he⟩ := (exactScreen114 (by decide : 0<M114)
    (fun p _ h => h.trans (baseDvd114 U114 1 0))).mp h
  apply firstSharp114 hs.1 _ (he.of_dvd (by decide))
  intro p hp hd
  have hg : n.gcd M114=7*71 := he.gcd_eq.trans factorsSharp114.2.1
  rw [←hg]
  exact Nat.dvd_gcd hd ((hs.2 p hp hd).trans (baseDvd114 U114 1 0))

theorem excludeSharp114 : ¬match113 U114 1 := by
  have hm : Squarefree (47*21523 : ℕ) :=
    (Nat.squarefree_mul (by decide : Nat.Coprime 47 21523)).mpr
      ⟨(show Nat.Prime 47 by decide).squarefree,(show Nat.Prime 21523 by norm_num).squarefree⟩
  apply excludeMix114 (r:=19) (m:=47*21523) (by decide) (by decide)
    (Nat.coprime_one_right _) (by decide) (by decide) (by decide) hm
  intro l hl hh
  change l∣7*71*857*19 at hh
  rw [hl.dvd_mul,hl.dvd_mul,hl.dvd_mul] at hh
  rcases hh with ((h|h)|h)|h
  · have := (Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 7)).mp h
    subst l
    right
    decide
  · have := (Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 71)).mp h
    subst l
    right
    decide
  · have := (Nat.prime_dvd_prime_iff_eq hl (by norm_num : Nat.Prime 857)).mp h
    subst l
    right
    decide
  exact Or.inl ((Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 19)).mp h)

end Stage114
