import Main112
import Mathlib.NumberTheory.Multiplicity

/-!
A principal unit a with v_p(a - 1) = b generates the classes 1 mod p^b
at every finite level, even restricting exponents to multiples of S prime
to p, above any prescribed threshold. For p = 2 we use b ≥ 2. Injectivity
of the quotient digits follows from LTE, and then finiteness gives existence.
-/
namespace Stage113
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112
set_option maxHeartbeats 2300000

private theorem lteProbe113 {p a b : ℕ} (hp : p.Prime) (ha : 0<a)
    (hb : 0<b) (hb2 : p=2 → 2≤b) (hpa : ¬p∣a)
    (hd : p^b ∣ a-1) (he : ¬p^(b+1) ∣ a-1) (n : ℕ) :
    emultiplicity p (a^n-1) = b + emultiplicity p n := by
  rw [←emultiplicity_eq_of_dvd_of_not_dvd hd he]
  rcases hp.eq_two_or_odd with rfl|ho
  · have h4 : 4∣a-1 := (pow_dvd_pow 2 (hb2 rfl)).trans hd
    have hi : (4 : ℤ)∣(a:ℤ)-1 := by
      have H : (4 : ℤ)∣↑(a-1) := by exact_mod_cast h4
      rwa [Nat.cast_sub ha,Nat.cast_one] at H
    have H := Int.two_pow_sub_pow' n hi (by exact_mod_cast hpa)
    rw [one_pow] at H
    iterate 3 rw [←Int.natCast_emultiplicity]
    rw [Nat.cast_sub (show 1≤a^n from pow_pos ha _),Nat.cast_sub ha]
    push_cast
    exact H
  · simpa using Nat.emultiplicity_pow_sub_pow hp (Nat.odd_iff.mpr ho)
      ((dvd_pow_self p hb.ne').trans hd) hpa n

private theorem injectProbe113 {p a b S n c i j : ℕ} (hp : p.Prime)
    (ha : 0<a) (hb : 0<b) (hb2 : p=2 → 2≤b) (hpa : ¬p∣a)
    (hd : p^b ∣ a-1) (he : ¬p^(b+1) ∣ a-1) (hS : ¬p∣S)
    (hc : ¬p∣c) (hij : i≤j)
    (h : c*a^(S*i) ≡ c*a^(S*j) [MOD p^(b+n)]) :
    p^n ∣ j-i := by
  have H := Nat.ModEq.cancel_left_of_coprime (hp.coprime_pow_of_not_dvd hc).symm h
  have h1 : a^(S*i)*1 ≡ a^(S*i)*a^(S*(j-i)) [MOD p^(b+n)] := by
    rw [mul_one,←pow_add,←mul_add,Nat.add_sub_of_le hij]
    exact H
  have hh := Nat.ModEq.cancel_left_of_coprime
    ((hp.coprime_pow_of_not_dvd hpa).pow_left (S*i)).symm h1
  have hh' := pow_dvd_iff_le_emultiplicity.mp
    ((Nat.modEq_iff_dvd' (show 1≤a^(S*(j-i)) from pow_pos ha _)).mp hh)
  rw [lteProbe113 hp ha hb hb2 hpa hd he,Nat.cast_add] at hh'
  have hv : p^n∣S*(j-i) := pow_dvd_iff_le_emultiplicity.mpr
    ((WithTop.add_le_add_iff_left (by simp : (b:ℕ∞) ≠ ⊤)).mp hh')
  exact (hp.coprime_pow_of_not_dvd hS).symm.dvd_of_dvd_mul_left hv

private theorem combineProbe113 {p n b x y : ℕ} (h : x ≡ y [MOD p^b])
    (hd : x/p^b ≡ y/p^b [MOD p^n]) : x ≡ y [MOD p^(b+n)] := by
  rw [pow_add]
  have H := (hd.mul_left' (p^b)).add_right (x%p^b)
  rw [Nat.div_add_mod,show x%p^b=y%p^b from h,Nat.div_add_mod] at H
  exact H

theorem digitProbe113 {p a b S c w d : ℕ} (hp : p.Prime) (ha : 0<a)
    (hb : 0<b) (hb2 : p=2 → 2≤b) (hpa : ¬p∣a)
    (hd : p^b ∣ a-1) (he : ¬p^(b+1) ∣ a-1) (hS : ¬p∣S)
    (hc : ¬p∣c) (ht : c+w ≡ d [MOD p^b]) (n B : ℕ) :
    ∃ t : ℕ, B≤t ∧ c*a^(S*t)+w ≡ d [MOD p^n] := by
  let f := fun i : ℕ => c*a^(S*(B+i))+w
  have hf (i : ℕ) : f i ≡ d [MOD p^b] := by
    have h := ((((Nat.modEq_iff_dvd' (show 1≤a from ha)).mpr hd).symm.pow (S*(B+i))).mul_left c).add_right w
    rw [one_pow,mul_one] at h
    exact h.trans ht
  let g : Fin (p^n) → Fin (p^n) := fun i =>
    ⟨(f i.val/p^b)%(p^n),Nat.mod_lt _ (pow_pos hp.pos _)⟩
  have aux {i j : Fin (p^n)} (hij : i.val≤j.val) (h : g i=g j) : i=j := by
    have H := combineProbe113 ((hf i.val).trans (hf j.val).symm)
      (show f i.val/p^b ≡ f j.val/p^b [MOD p^n] from congrArg Fin.val h)
    have hh := injectProbe113 hp ha hb hb2 hpa hd he hS hc
      (Nat.add_le_add_left hij B) (Nat.ModEq.add_right_cancel' w H)
    have hj := j.isLt
    apply Fin.ext
    by_contra hn
    have := Nat.le_of_dvd (by omega : 0 < B+j.val-(B+i.val)) hh
    omega
  have hinj : Function.Injective g := by
    intro i j h
    rcases le_total i.val j.val with h'|h'
    · exact aux h' h
    · exact (aux h' h.symm).symm
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hinj
    ⟨(d/p^b)%(p^n),Nat.mod_lt _ (pow_pos hp.pos _)⟩
  have H := combineProbe113 (hf i.val)
    (show f i.val/p^b ≡ d/p^b [MOD p^n] from congrArg Fin.val hi)
  exact ⟨B+i.val,by omega,H.of_dvd (pow_dvd_pow _ (by omega))⟩

end Stage113
