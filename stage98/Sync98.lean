import Moves97

/-! Synchronizing signed prime-power constraints via one common multiplier.
    F need only be a positive divisor of the difference. -/
namespace Stage98
open Stage95 Stage97
set_option maxHeartbeats 1500000

def base98 (F a b : ℕ) := a / F.gcd b

theorem syncBase98 {F a b u : ℕ} (ha : 0<a) (hab : a<b) (hu : b-a=F*u) :
    F.gcd b * base98 F a b = a ∧
    base98 F a b + step97 F b * u = top97 F b := by
  have hd : F.gcd b ∣ a := by
    apply (Nat.dvd_sub_iff_right hab.le (Nat.gcd_dvd_right _ _)).mp
    rw [hu]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have h : F.gcd b * base98 F a b = a := Nat.mul_div_cancel' hd
  refine ⟨h,?_⟩
  apply Nat.mul_left_cancel (Nat.gcd_pos_of_pos_right F (ha.trans hab))
  rw [Nat.mul_add,h,←Nat.mul_assoc,step97,top97,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  omega

theorem syncRow98 {F a b u c : ℕ} (ha : 0<a) (hab : a<b) (hu : b-a=F*u) :
    c∣base98 F a b ↔ step97 F b * u ≡ top97 F b [MOD c] := by
  have he := (syncBase98 ha hab hu).2
  rw [Nat.modEq_iff_dvd' (show step97 F b * u ≤ top97 F b by omega),
    show top97 F b - step97 F b * u = base98 F a b by omega]

/-- At every prime of a prescribed lower entry, equality of the
residue at one level and failure at the next specify the exact exponent. -/
theorem syncExact98 {F a b u p k : ℕ} (ha : 0<a) (hab : a<b) (hu : b-a=F*u)
    (hp : p.Prime) :
    a.factorization p = (F.gcd b).factorization p + k ↔
      (step97 F b * u ≡ top97 F b [MOD p^k] ∧
        ¬step97 F b * u ≡ top97 F b [MOD p^(k+1)]) := by
  have hg := Nat.gcd_pos_of_pos_right F (ha.trans hab)
  have he := (syncBase98 ha hab hu).1
  have hv : 0<base98 F a b := Nat.pos_of_mul_pos_left (he.symm ▸ ha)
  have he' : a.factorization p =
      (F.gcd b).factorization p + (base98 F a b).factorization p := by
    conv_lhs => rw [←he,Nat.factorization_mul hg.ne' hv.ne',Finsupp.add_apply]
  rw [←syncRow98 ha hab hu,←syncRow98 ha hab hu,
    hp.pow_dvd_iff_le_factorization hv.ne',hp.pow_dvd_iff_le_factorization hv.ne']
  omega

/-- A drop from a to b by k fixes the residue of the multiplier
to an additional k levels beyond the valuation of the reduced upper entry. -/
theorem syncDrop98 {F a b u p k : ℕ} (ha : 0<a) (hab : a<b) (hu : b-a=F*u)
    (hp : p.Prime) :
    a.factorization p = b.factorization p + k ↔
      (step97 F b * u ≡ top97 F b [MOD p^((top97 F b).factorization p + k)] ∧
        ¬step97 F b * u ≡ top97 F b [MOD p^((top97 F b).factorization p + k + 1)]) := by
  have hb := ha.trans hab
  have hg := Nat.gcd_pos_of_pos_right F hb
  have he : F.gcd b * top97 F b = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hv : 0<top97 F b := Nat.pos_of_mul_pos_left (he.symm ▸ hb)
  have he' : b.factorization p =
      (F.gcd b).factorization p + (top97 F b).factorization p := by
    conv_lhs => rw [←he,Nat.factorization_mul hg.ne' hv.ne',Finsupp.add_apply]
  rw [←syncExact98 ha hab hu hp]
  omega

/-- A rise by k is equivalent to a fixed valuation of the multiplier.
No sign choice may be changed between two test moduli. -/
theorem syncRise98 {F a b u p k : ℕ} (ha : 0<a) (hab : a<b) (hu : b-a=F*u)
    (_hp : p.Prime) (hk : 0<k) :
    a.factorization p + k = b.factorization p ↔
    u.factorization p + k = (top97 F b).factorization p := by
  have hb := ha.trans hab
  have hg := Nat.gcd_pos_of_pos_right F hb
  have he : F.gcd b * top97 F b = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hv : 0<top97 F b := Nat.pos_of_mul_pos_left (he.symm ▸ hb)
  have he' : b.factorization p =
      (F.gcd b).factorization p + (top97 F b).factorization p := by
    conv_lhs => rw [←he,Nat.factorization_mul hg.ne' hv.ne',Finsupp.add_apply]
  have hd := Nat.sub_pos_of_lt hab
  have hm := congrArg (fun z : ℕ => z.factorization p) (Nat.gcd_self_sub_right hab.le)
  dsimp only at hm
  rw [Nat.factorization_gcd hb.ne' hd.ne',Nat.factorization_gcd hb.ne' ha.ne',
    Finsupp.inf_apply,Finsupp.inf_apply,hu] at hm
  rw [hu] at hd
  have hf := Nat.pos_of_mul_pos_right hd
  have hh := Nat.pos_of_mul_pos_left hd
  rw [Nat.factorization_mul hf.ne' hh.ne',Finsupp.add_apply] at hm
  rw [Nat.factorization_gcd hf.ne' hb.ne',Finsupp.inf_apply] at he'
  omega

theorem syncDvd98 {F a b u : ℕ} (ha : 0<a) (hab : a<b) (hu : b-a=F*u) :
    part95 a b 1 ∣ base98 F a b := by
  unfold part95 base98
  rw [pow_one]
  exact Nat.div_dvd_div_left (Nat.gcd_dvd_left _ _)
    (Nat.dvd_gcd ⟨_,(syncBase98 ha hab hu).1.symm⟩ (Nat.gcd_dvd_right _ _))

end Stage98
