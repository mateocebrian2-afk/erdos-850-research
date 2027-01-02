import HenselAnchor117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2400000

theorem shiftAnchor117 {u v z p b L d : ℕ} (hu : 0<u) (hv : 0<v) (hne : u≠v)
    (hu4 : u≠4*v) (hp : p.Prime) (hb : v+4*u*(u+v)<2^b) (hb0 : 0<b)
    (hL : ¬p∣L) (hd : 4*b≤d) (hl : layer114 u v (L*p^d) z) :
    ∃ w : ℕ, z ≡ w [MOD v*(L*p^b)] ∧ ∀ i : ℕ, i≤2 →
      (p^(3*b)∣target114 z u v i → p^(d+1)∣target114 w u v i) ∧
      (p∣target114 z u v i → ¬p^(3*b)∣target114 z u v i → z=w) := by
  by_cases he : ∃ j : ℕ, j≤2 ∧ p^(3*b)∣target114 z u v j
  · obtain ⟨j,hj,hj'⟩ := he
    obtain ⟨w,hw,ht⟩ := henselAnchor117 hu hv hne hu4 hj hp hb hL hj' (d+1)
    have hpm : p∣L*p^d := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    have hpp := dvd_pow_self p (by omega : 3*b≠0)
    refine ⟨w,hw,?_⟩
    intro i hi
    have huq (h : p∣target114 z u v i) : i=j := by
      by_contra hn
      have hh := Nat.dvd_gcd (Nat.dvd_gcd h hpm) (Nat.dvd_gcd (hpp.trans hj') hpm)
      rw [(hl.2.2 i j hi hj hn).gcd_eq_one] at hh
      exact hp.not_dvd_one hh
    constructor
    · intro h
      rwa [huq (hpp.trans h)]
    intro h hn
    exact (hn (by rwa [huq h])).elim
  exact ⟨z,Nat.ModEq.rfl,fun i hi => ⟨fun h => (he ⟨i,hi,h⟩).elim,fun _ _ => rfl⟩⟩

end Stage117
