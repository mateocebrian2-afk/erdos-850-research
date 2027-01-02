import ExampleLock117
import Mixed117
import ProjectLock117
import Minimal117
import Decision117
import FourAnchor117
import ConcreteFamily117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

def modulus117 (u v A : ℕ) := A^bound117 u v A (depth117 u v A)

/-- A single finite test for any given finite set of primes. -/
theorem main117 {u v A : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v)
    (hA : 0<A) (hd : pool114 u v∣A) :
    complete117 u v A ↔
      ∃ z : ℕ, z<v*modulus117 u v A ∧ layer114 u v (modulus117 u v A) z := by
  have hb := depthSpec117 hA hd
  rw [←finite117 hu hv hc hne hA hd hb]
  refine ⟨?_,fun ⟨z,_,hz⟩ => ⟨z,hz⟩⟩
  rintro ⟨z,hz⟩
  let M := modulus117 u v A
  have hm : 0<M := pow_pos hA _
  have hk : 0<bound117 u v A (depth117 u v A) :=
    (Nat.mul_pos (by decide : 0<4) hb.2.1).trans_le (le_max_left _ _)
  exact ⟨z%(v*M),Nat.mod_lt _ (Nat.mul_pos hv hm),
    direct116 hm (hd.trans (dvd_pow_self _ hk.ne')) hv (Nat.mod_modEq z (v*M)).symm hz⟩

/-- All depths for all finite supports reduce to varying just the external support.
No assertion of sufficiency for matches is made. -/
theorem global117 {u v : ℕ}
    (hu : 0<u) (hv : 0<v) (hc : u.Coprime v) (hne : u≠v) :
    (∀ N : ℕ, 0<N → pool114 u v∣N → ∃ z : ℕ, layer114 u v N z) ↔
    ∀ W : ℕ, 0<W → (pool114 u v).Coprime W →
      let M := modulus117 u v (pool114 u v*W)
      ∃ z : ℕ, z<v*M ∧ layer114 u v M z := by
  let P := pool114 u v
  have hp0 : 0<P := lt_of_lt_of_le (by decide : 0<2) (poolSize114 hu hv hne).1
  constructor
  · intro H W hw _
    apply (main117 hu hv hc hne (Nat.mul_pos hp0 hw) (dvd_mul_right _ _)).mp
    exact fun N hs hd => H N hs.1 hd
  intro H N hn hd
  obtain ⟨h,W,_,hw,hco,hdiv⟩ := split116 P hn
  have hh := (main117 hu hv hc hne (Nat.mul_pos hp0 hw) (dvd_mul_right _ _)).mpr (H W hw hco)
  refine hh _ ⟨hn,?_⟩ hd
  intro p hp hpn
  exact (hp.dvd_mul.mp (hpn.trans hdiv)).elim
    (fun h => dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow h) _) (fun h => dvd_mul_of_dvd_right h _)

end Stage117
