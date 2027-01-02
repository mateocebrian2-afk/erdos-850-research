import Direct116
import Reflect116
import Center116

namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

def height116 (u T : ℕ) := T+u*block95 T+2

theorem recover116 {u v z a b r T : ℕ} (hu : 0<u) (hv : 0<v)
    (hne : u≠v) (hr : 0<r) (hl : layer114 u v ((pool114 u v)^r) z)
    (ha : a ≡ poly112 z u v 0 [MOD 2*u*(v*(pool114 u v)^r)])
    (hb : b ≡ poly112 z u v 2 [MOD 2*u*(v*(pool114 u v)^r)])
    (ht : a+b≤T) (hs : height116 u T<2^r) :
    ∃ x : ℕ, x≤T ∧ candidate114 u v x r := by
  let M := (pool114 u v)^r
  have hp := (poolSize114 hu hv hne).1
  have hm : 0<M := pow_pos (by omega) _
  have hd : pool114 u v∣M := dvd_pow_self _ hr.ne'
  obtain ⟨X,hX,h⟩ := center116 hu ha hb
  have hpos : X≠0 := by
    intro he
    apply (boundary116 hv hl).1
    rw [he,add_zero] at h
    exact h.elim id id
  obtain ⟨x,hx⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  rw [hx] at h hX
  have hxl : x≤T := by omega
  have hly : layer114 u v M x := by
    rcases h with h|h
    · exact direct116 hm hd hv (Nat.ModEq.add_right_cancel' 1 h) hl
    apply reflect116 hv hm hd _ hl
    rwa [show z+x+2=z+1+x.succ by omega]
  refine ⟨x,hxl,(boundary116 hv hly).2,?_,hly⟩
  apply lt_of_le_of_lt _ hs
  have hdiv := Nat.div_le_self (u*block95 x) v
  have hbl : block95 x ≤ block95 T := by unfold block95;gcongr
  unfold height116
  have := Nat.mul_le_mul_left u hbl
  omega

theorem centerDiv116 {u v A k r : ℕ} (hd : pool114 u v∣A) (hk : r+2≤k) :
    2*u*(v*(pool114 u v)^r)∣A^k := by
  have huv : u*v∣pool114 u v := by
    unfold pool114
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  rw [show 2*u*(v*(pool114 u v)^r)=((2*(u*v))*(pool114 u v)^r) by ring]
  apply dvd_trans _ (pow_dvd_pow A hk)
  rw [add_comm r,pow_add,pow_two]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul ((evenPool116 u v).trans hd) (huv.trans hd))
    (pow_dvd_pow_of_dvd hd r)

end Stage116
