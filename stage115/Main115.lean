import Square115
import Precision115
import Independent115
import MainOrder115
import UnitGap115

/-! Simultaneous tests at the initial primes are never sufficient
for these two steps, even allowing arbitrary nonuniform depths.
The external modulus 3 gives one obstruction at every lower residue. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

theorem main115 {u : ℕ} (hu : u=16777217 ∨ u=34668545) :
    let P := pool114 u 1
    (∀ M : ℕ, P∣M → supported114 P M → ∃ x : ℕ, layer114 u 1 M x) ∧
    (∀ h : ℕ, 0<h → ∃ x : ℕ, layer114 u 1 (P^h) x) ∧
    (∀ M x : ℕ, 0<M → P∣M → 3∣M → ¬layer114 u 1 M x) ∧
    ¬ match113 u 1 := by
  intro P
  have hp : 0<P := by unfold P;rcases hu with rfl|rfl <;> decide
  have all (M : ℕ) (hd : P∣M) (hs : supported114 P M) : ∃ x : ℕ, layer114 u 1 M x := by
    unfold P at hd hs
    rcases hu with rfl|rfl
    · exact passModel115 hs.1 hd hs
    exact passWide115 hs.1 hd hs
  refine ⟨all,fun h hh => all (P^h) (dvd_pow_self _ hh.ne')
      ⟨pow_pos hp h,fun _ hq hd => hq.dvd_of_dvd_pow hd⟩,
    fun _ _ hM hd hm => rejected115 hu hM hd hm,?_⟩
  intro hm
  have hu0 : 0<u := by omega
  have ht := (allDepth114 hu0 (by decide : 0<1) (Nat.coprime_one_right _) hm).2
  obtain ⟨x,_,hl⟩ := ht (3*P) (by positivity) (dvd_mul_left _ _)
  exact rejected115 hu (by positivity) (dvd_mul_left _ _) (dvd_mul_right _ _) hl

theorem escape115 {u x h : ℕ} (hu : u=16777217 ∨ u=34668545) (hx : 0<x)
    (hl : layer114 u 1 ((pool114 u 1)^h) x) :
    2^h ≤ x+u*block95 x+2 := by
  by_contra! hsize
  have hn := (main115 hu).2.2.2
  apply hn
  apply recover114 (x:=x) (h:=h) (by omega) (by decide) (Nat.coprime_one_right _) (by omega)
  exact ⟨hx,by simpa only [Nat.div_one] using hsize,hl⟩

end Stage115
