import SplitAnchor117
import SupportAnchor117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2400000

theorem rowAnchor117 {u v z w M N i p h : ℕ} (hv : 0<v) (hc : u.Coprime v)
    (hz : layer114 u v M z) (hw : layer114 u v N w)
    (hi : i≤2) (hp : p.Prime) (hm : p∣M) (hn : p∣N) (hh : 0<h)
    (ha : p^(2*h)∣target114 z u v i) (hb : p^(2*h)∣target114 w u v i) :
    z ≡ w [MOD p^h] ∨ (i=1 ∨ p=3) ∧ p^h∣z+w+(3-i) := by
  have ha' := (dvd_pow_self p (by omega : 2*h≠0)).trans ha
  have hb' := (dvd_pow_self p (by omega : 2*h≠0)).trans hb
  have hu := unitAnchor117 hc hp ha'
  rcases compareAnchor117 hi hp hu (polyAnchor117 ha) (polyAnchor117 hb) with hs|hs
  · exact Or.inl hs
  refine Or.inr ⟨?_,hs⟩
  have hsum := (dvd_pow_self p hh.ne').trans hs
  have hz' := supportAnchor117 hv hz hi hp hm ha'
  have hw' := supportAnchor117 hv hw hi hp hn hb'
  have htot := dvd_add hz' hw'
  interval_cases i
  · right
    have h3 := Nat.dvd_sub hsum htot
    rw [show z+w+(3-0)-(z+0+(w+0))=3 by omega] at h3
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
  · exact Or.inl rfl
  right
  have h3 := Nat.dvd_sub htot hsum
  rw [show z+2+(w+2)-(z+w+(3-2))=3 by omega] at h3
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3

end Stage117
