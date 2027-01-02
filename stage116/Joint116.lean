import Propagate116

namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

theorem multiply116 {u v W t : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hw : 0<W) (hco : (pool114 u v).Coprime W)
    (hl : passes116 u v (packet116 u v W)) (ht : supported114 W t) :
    passes116 u v (packet116 u v W*t) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases he : t=1
    · rwa [he,mul_one]
    obtain ⟨p,hp,hpt⟩ := Nat.exists_prime_and_dvd he
    have hd := ht.2 p hp hpt
    have hs : supported114 W (t/p) :=
      ⟨Nat.div_pos (Nat.le_of_dvd ht.1 hpt) hp.pos,
        fun q hq h => ht.2 q hq (h.trans (Nat.div_dvd_of_dvd hpt))⟩
    have hg := ih _ (Nat.div_lt_self ht.1 hp.one_lt) hs
    obtain ⟨hb,hb'⟩ := packetSpec116 u v hw
    have hst : supported114 W (packet116 u v W*(t/p)) :=
      ⟨Nat.mul_pos hb.1 hs.1,fun q hq h =>
        (hq.dvd_mul.mp h).elim (hb.2 q hq) (hs.2 q hq)⟩
    have hh := propagate116 hu hv hc hne hw hco hst hp hd
      ((hb' p hp hd).trans (dvd_mul_right _ _)) hg
    rwa [mul_assoc,Nat.div_mul_cancel hpt] at hh

/-- All auxiliary exponents on a finite set reduce to one simultaneous test. -/
theorem joint116 {u v W : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hw : 0<W) (hco : (pool114 u v).Coprime W) :
    passes116 u v (packet116 u v W) ↔
      ∀ t : ℕ, supported114 W t → passes116 u v t := by
  refine ⟨?_,fun h => h _ (packetSpec116 u v hw).1⟩
  intro hl t ht h hh
  have hp := (poolSize114 hu hv hne).1
  have hp' := pow_pos (show 0<pool114 u v by omega) h
  obtain ⟨z,hz⟩ := multiply116 hu hv hc hne hw hco hl ht h hh
  have hd : (pool114 u v)^h*t∣(pool114 u v)^h*(packet116 u v W*t) :=
    Nat.mul_dvd_mul (dvd_refl _) (dvd_mul_left _ _)
  exact ⟨z,down116 (Nat.mul_pos hp' ht.1) (dvd_mul_of_dvd_left (dvd_pow_self _ hh.ne') _)
    hd (Nat.mul_pos hp' (Nat.mul_pos (packetSpec116 u v hw).1.1 ht.1)) hz⟩

end Stage116
