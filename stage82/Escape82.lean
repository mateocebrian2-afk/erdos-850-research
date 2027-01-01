import Normalized82

namespace Stage82
set_option maxHeartbeats 1300000
/-- The normalized equations alone have a compatible local class for
    every even multiple of 3, at any fixed D. This is not a family member. -/
theorem escape82 {M : ℕ} (hm : 2≤M) (D : ℕ) :
    Local82 M 1 D 1 (M-2) := by
  intro l hl h5 _ hd
  letI : Fact l.Prime := ⟨hl⟩
  have h3 : (3:ZMod l)≠0 := by
    exact_mod_cast (show (↑(3:ℕ):ZMod l) ≠ 0 by
      rw [Ne,ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hM : (3:ZMod l)^M=1 := by
    obtain ⟨j,hj⟩ := hd
    rw [hj,pow_mul,ZMod.pow_card_sub_one_eq_one h3,one_pow]
  have hX : (1:ZMod l)+2^1*1^6=3 := by ring
  refine ⟨1,one_ne_zero,hX.trans_ne h3,?_⟩
  rw [hX,←pow_add,show M-2+3=M+1 by omega,pow_succ (3:ZMod l) M,hM]
  ring

end Stage82
#print axioms Stage82.escape82
