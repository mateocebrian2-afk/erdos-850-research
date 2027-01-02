import Branch116
import MainLift116

namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

/-- A deep obstruction at the new prime is already visible at the cap
after increasing the precision on the original primes. -/
theorem raise116 {u v A p M N s z : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (ha : 0<A) (hd : pool114 u v∣A) (hp : p.Prime) (hpA : ¬p∣A)
    (hm : 0<M) (hdm : pool114 u v∣M) (hdiv : M∣A^s)
    (hn : 0<N) (hk : (pool114 u v)^(precision116 u v M+2)∣N)
    (hcap : M*p^(capLift116 u v A p)∣N) (hl : layer114 u v N z) :
    (∃ x : ℕ, x≤span116 u v M ∧ candidate114 u v x (precision116 u v M)) ∨
      ∀ d : ℕ, layer114 u v (M*p^d) z := by
  have hp0 : 0<pool114 u v := Nat.pos_of_dvd_of_pos hd ha
  have ho : Odd p := hp.odd_of_ne_two (by
    rintro rfl;exact hpA ((evenPool116 u v).trans hd))
  rcases branch116 hu hv hc hne hp0 (dvd_refl _) hm hn (le_refl _) hk
      ((dvd_mul_right _ _).trans hcap) hl with h|h
  · exact Or.inl h
  exact Or.inr (coverLift116 ha hd hm hdiv hdm hp hpA ho h
    (down116 (Nat.mul_pos hm (pow_pos hp.pos _)) (hdm.trans (dvd_mul_right _ _)) hcap hn hl))

theorem cutoff116 {u v A p : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (ha : 0<A) (hd : pool114 u v∣A) (hp : p.Prime) (hpA : ¬p∣A) :
    (∀ k : ℕ, 0<k → ∃ z : ℕ, layer114 u v (A^k*p^(capLift116 u v A p)) z) ↔
    (∀ h : ℕ, 0<h → ∃ z : ℕ, ∀ d : ℕ, layer114 u v (A^h*p^d) z) := by
  refine ⟨?_,fun H k hk => ?_⟩
  · intro H h hh
    let r := precision116 u v (A^h)+2
    let k := h+r
    have hk : 0<k := Nat.add_pos_left hh _
    have hm := hd.trans (dvd_pow_self _ hh.ne')
    obtain ⟨z,hz⟩ := H k hk
    have hpp := pow_pos hp.pos (capLift116 u v A p)
    have h1 : (pool114 u v)^r ∣ A^k := (pow_dvd_pow_of_dvd hd r).trans
      (pow_dvd_pow A (Nat.le_add_left _ _))
    rcases raise116 hu hv hc hne ha hd hp hpA (pow_pos ha h) hm (dvd_refl _)
        (Nat.mul_pos (pow_pos ha k) hpp) (h1.trans (dvd_mul_right _ _))
        (Nat.mul_dvd_mul (pow_dvd_pow _ (Nat.le_add_right h r)) (dvd_refl _)) hz with he|he
    · obtain ⟨_,_,hx⟩ := he
      obtain ⟨x,y,hx0,hxy,hs,eq⟩ := recover114 hu hv hc hne hx
      exact ⟨x,fun d => layer114_of_match hx0 hxy hs hu hv hc eq
        (Nat.mul_pos (pow_pos ha h) (pow_pos hp.pos d)) (hm.trans (dvd_mul_right _ _))
        Nat.ModEq.rfl⟩
    exact ⟨z,he⟩
  obtain ⟨z,hz⟩ := H k hk
  exact ⟨z,hz _⟩

end Stage116
