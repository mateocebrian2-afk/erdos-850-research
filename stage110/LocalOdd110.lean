import TreeOdd110
import FixedOdd109

/-! A lift modulo 25 shortens the simultaneous period drastically. -/
namespace Stage110
open Stage109
set_option maxHeartbeats 4000000

theorem squareFiveOdd110 {q b : ℕ} (hq : q%5=2 ∨ q%5=3) (hb : Odd b) :
    q^b%5=2 ∨ q^b%5=3 := by
  obtain ⟨i,rfl⟩ := hb
  have hh : q^2 ≡ 4 [MOD 5] := by
    unfold Nat.ModEq
    rw [Nat.pow_mod]
    rcases hq with h|h <;> rw [h]
  have h4 : 4^i%5=1 ∨ 4^i%5=4 := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [pow_succ,Nat.mul_mod]
      rcases ih with h|h <;> rw [h] <;> decide
  have h := (hh.pow i).mul_right q
  rw [←pow_mul,←pow_succ] at h
  unfold Nat.ModEq at h
  rw [h,Nat.mul_mod]
  rcases h4 with h|h <;> rcases hq with g|g <;> rw [h,g] <;> decide

theorem liftFiveOdd110 {X B K q : ℕ} (he : 2*B+K=(K+2)*X^2)
    (hb : B%5=2 ∨ B%5=3) (hk : K%5=1 ∨ K%5=4)
    (hl : localOdd109 q K B 5) : 25∣2*B+K := by
  obtain ⟨_,z,hz,h0,h1,_⟩ := hl
  have hh : (2*B+K)%5=0 := by
    have hh := h0
    rw [Nat.add_mod,Nat.mul_mod 2 B,Nat.mul_mod (K+2),Nat.add_mod K] at hh
    rw [Nat.pow_mod (z*B),Nat.mul_mod z B] at h1
    rw [Nat.add_mod,Nat.mul_mod 2 B]
    interval_cases z <;> rcases hb with b|b <;> rcases hk with k|k <;>
      norm_num [b,k] at * <;> rw [Nat.add_mod,Nat.mul_mod 2 B] at h0 <;> exact h0
  rw [he] at hh ⊢
  have h5 : 5∣X := Nat.prime_five.dvd_of_dvd_pow
    ((Nat.prime_five.dvd_mul.mp (Nat.dvd_iff_mod_eq_zero.mpr hh)).resolve_left (by omega))
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h5 2) _

theorem trueLocalOdd110 {q K B p : ℕ} (hp : p≠5) (hp9 : p≠9) (hp25 : p≠25)
    (hl : localOdd109 q K B p) : goodOdd110 (q%p) (K%p) (B%p) p=true := by
  obtain ⟨h0,z,hz,h1,h2,h3⟩ := hl
  have hk : K%p ≡ K [MOD p] := Nat.mod_mod _ _
  have hb : B%p ≡ B [MOD p] := Nat.mod_mod _ _
  have hpair := ((hb.mul_left 2).add hk).trans ((show 2*B+K ≡ (K+2)*z^2 [MOD p] from h1).trans
    (((hk.add_right 2).mul_right (z^2)).symm))
  have hz' := (hb.mul_left z).pow 2
  simp only [goodOdd110,beq_iff_eq,hp,hp9,hp25,if_false,false_or,Bool.or_eq_true,Bool.and_eq_true,
    bne_iff_ne,List.any_eq_true,List.mem_range]
  refine ⟨?_,z,hz,⟨?_,?_⟩,?_⟩
  · by_cases h : q%p=0
    · rcases h0 (Nat.dvd_iff_mod_eq_zero.mpr h) with h'|h'
      · exact Or.inl (Or.inr h')
      exact Or.inr h'
    exact Or.inl (Or.inl h)
  · rw [←pow_two]
    exact hpair
  · rw [←pow_two,←pow_two]
    exact or_iff_not_imp_left.mpr fun h => h2 ((show (z*(B%p))^2%p=(z*B)^2%p from hz').symm.trans (not_not.mp h))
  rw [←pow_two]
  exact or_iff_not_imp_left.mpr fun h => Nat.dvd_iff_mod_eq_zero.mp
    (((hk.add_right 3).dvd_iff (dvd_refl _)).mpr (h3 (not_not.mp h)))
end Stage110
