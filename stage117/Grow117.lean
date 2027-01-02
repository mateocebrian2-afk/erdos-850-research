import Step117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

theorem grow117 {u v A b N : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hA : 0<A) (hd : pool114 u v∣A) (hb : valid117 u v A b)
    (hf : anchors116 u v f) (hr : rooted116 u v f (A^(4*b)))
    (hs : supported114 A N) : rooted116 u v f (A^(4*b)*N) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : N=1
    · rwa [h,mul_one]
    obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd h
    have ht : supported114 A (N/p) :=
      ⟨Nat.div_pos (Nat.le_of_dvd hs.1 hpn) hp.pos,
        fun q hq h => hs.2 q hq (h.trans (Nat.div_dvd_of_dvd hpn))⟩
    have hg := ih _ (Nat.div_lt_self hs.1 hp.one_lt) ht
    have hM : supported114 A (A^(4*b)*(N/p)) :=
      ⟨Nat.mul_pos (pow_pos hA _) ht.1,fun q hq h =>
        (hq.dvd_mul.mp h).elim hq.dvd_of_dvd_pow (ht.2 q hq)⟩
    have hh := step117 hu hv hc hne hA hd hp (hs.2 _ hp hpn) hb hM (dvd_mul_right _ _) hf hg
    rwa [mul_assoc,Nat.div_mul_cancel hpn] at hh

theorem finiteRoot117 {u v A b : ℕ} {f : triple116 u v}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hA : 0<A) (hd : pool114 u v∣A) (hb : valid117 u v A b)
    (hf : anchors116 u v f) :
    rooted116 u v f (A^(4*b)) ↔
      ∀ N : ℕ, supported114 A N → pool114 u v∣N → rooted116 u v f N := by
  refine ⟨?_,fun H => H _ ⟨pow_pos hA _,fun _ hp h => hp.dvd_of_dvd_pow h⟩
    (hd.trans (dvd_pow_self _ (Nat.mul_pos (by decide : 0<4) hb.2.1).ne'))⟩
  intro hr N hs hN
  exact rootedDown116 hs.1 hN (Nat.mul_pos (pow_pos hA _) hs.1) (dvd_mul_left _ _)
    (grow117 hu hv hc hne hA hd hb hf hr hs)

end Stage117
