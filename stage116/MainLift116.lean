import UniformLift116
import SignLift116

/-! Only cyclic 2-primary quotients can separate the central sign.
Restricting the primes available for the lift can destroy this reduction. -/
namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2300000

def twoLift116 (D m : ℕ) : Prop :=
  ∃ (K : Type) (_ : CommGroup K), Finite K ∧ IsCyclic K ∧
    IsPrimePow (Nat.card K) ∧ 2∣Nat.card K ∧
    ∃ χ : (ZMod ((D+1)*m))ˣ →* K,
      (∀ a∈primes114 ((D+1)*m) D, χ a=1) ∧ χ (-1)≠1

theorem mainLift116 {D m : ℕ} (hD : 0<D) (hm : 0<m)
    (hc : D.Coprime m) (hu : (D+1).Coprime m) :
    ¬centerLift116 D m ↔ twoLift116 D m := by
  rw [signLift116 hD hm hc hu]
  apply (imageGroup114 (Nat.mul_pos (Nat.succ_pos D) hm) D (-1)).trans
  constructor
  · rintro ⟨K,hK,hfin,hcy,hpp,χ,hprime,hne⟩
    have hh : χ (-1)^2=1 := by rw [←map_pow];simp
    have ho := ((Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hh)).resolve_left
      (fun h => hne (orderOf_eq_one_iff.mp h))
    have hd := orderOf_dvd_natCard (χ (-1))
    rw [ho] at hd
    exact ⟨K,hK,hfin,hcy,hpp,hd,χ,hprime,hne⟩
  rintro ⟨K,hK,hfin,hcy,hpp,_,χ,hprime,hne⟩
  exact ⟨K,hK,hfin,hcy,hpp,χ,hprime,hne⟩

theorem missingLift116 :
    (2:ℕ)^33 ≡ 1 [MOD 161] ∧ 3∣(2:ℕ)^33+160 ∧
      ¬∃ j : ℕ, 2^j ≡1 [MOD 161] ∧ 9∣2^j+160 := by
  refine ⟨by decide,by decide,?_⟩
  rintro ⟨j,h1,h2⟩
  have hh : ∀ i : Fin 6, ¬ (2^i.val ≡1 [MOD 7] ∧ 9∣2^i.val+160) := by decide
  have he : 2^j ≡ 2^(j%6) [MOD 63] := by
    conv => lhs;rw [←Nat.mod_add_div j 6,pow_add,pow_mul]
    simpa only [one_pow,mul_one] using
      (((by decide : (2:ℕ)^6 ≡ 1 [MOD 63]).pow (j/6)).mul_left (2^(j%6)))
  exact hh ⟨_,Nat.mod_lt j (by decide : 0<6)⟩ ⟨(he.symm.of_dvd (by decide : 7∣63)).trans
    (h1.of_dvd (by decide : 7∣161)),((he.add_right 160).dvd_iff (by decide : 9∣63)).mp h2⟩

end Stage116
