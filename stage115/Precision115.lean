import MainModel115
import MainWide115
import Reject115

/-! Exact classification on the enlarged prime set. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

theorem passModel115 {M : ℕ} (hM : 0<M) (hd : pool114 16777217 1∣M)
    (hs : supported114 (pool114 16777217 1) M) :
    ∃ x : ℕ, layer114 16777217 1 M x := by
  have hm := cap113 hM (by decide : 0<pool114 16777217 1) (Nat.lt_two_pow_self (n:=M)) hs.2
  obtain ⟨x,i,j,k,hi,hj,hk,h0,h1,h2,hp,hq,hr⟩ := mainModel115 M 1
  exact ⟨x,powerPass115 (p:=5) (q:=2) (r:=6710887) hM hd
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hp (dvd_pow hq (by decide)) hr hi hj hk (h0.of_dvd hm) (h1.of_dvd hm) (h2.of_dvd hm)⟩

theorem passWide115 {M : ℕ} (hM : 0<M) (hd : pool114 34668545 1∣M)
    (hs : supported114 (pool114 34668545 1) M) :
    ∃ x : ℕ, layer114 34668545 1 M x := by
  have hm := cap113 hM (by decide : 0<pool114 34668545 1) (Nat.lt_two_pow_self (n:=M)) hs.2
  obtain ⟨x,i,j,k,hi,hj,hk,h0,h1,h2,hp,hq,hr⟩ := mainWide115 M 1
  exact ⟨x,powerPass115 (p:=53) (q:=34668544) (r:=1308247) hM hd
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hp (pow_dvd_pow_of_dvd hq 2) hr hi hj hk (h0.of_dvd hm) (h1.of_dvd hm) (h2.of_dvd hm)⟩

theorem rejected115 {u M x : ℕ} (hu : u=16777217 ∨ u=34668545)
    (hM : 0<M) (hd : pool114 u 1∣M) (hm : 3∣M) : ¬layer114 u 1 M x := by
  rcases hu with rfl|rfl
  · exact rejectModel115 hM hd hm
  exact rejectWide115 hM hd hm

theorem classify115 {u M : ℕ} (hu : u=16777217 ∨ u=34668545) (hd : pool114 u 1∣M)
    (hs : supported114 (3*pool114 u 1) M) :
    (∃ x : ℕ, layer114 u 1 M x) ↔ ¬3∣M := by
  constructor
  · rintro ⟨x,hx⟩ h
    exact rejected115 hu hs.1 hd h hx
  intro h
  have hs' : supported114 (pool114 u 1) M := by
    refine ⟨hs.1,fun p hp hpm => (hp.dvd_mul.mp (hs.2 p hp hpm)).resolve_left ?_⟩
    intro h3
    rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3] at hpm
    exact h hpm
  rcases hu with rfl|rfl
  · exact passModel115 hs.1 hd hs'
  exact passWide115 hs.1 hd hs'

end Stage115
