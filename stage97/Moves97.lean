import Heavy96

/-! A local restriction for any known divisor F of the common difference.
The bounds and the modulus use only F and the upper entry b. -/
namespace Stage97
open Stage95 Stage96
set_option maxHeartbeats 1500000

def top97 (F b : ℕ) := b / F.gcd b
def step97 (F b : ℕ) := F / F.gcd b

def jump97 (a b p : ℕ) : ℕ :=
  (b.factorization p - a.factorization p) + (a.factorization p - b.factorization p)

/-- The upper bound for a drop keeps the complete p-part left in the upper entry. -/
def start97 (F b p k : ℕ) : Prop :=
  p.Prime ∧ p∣b ∧ ¬p∣step97 F b ∧ 0<k ∧
  (p^k ∣ top97 F b ∨ p^(k+(top97 F b).factorization p) + step97 F b ≤ top97 F b)

theorem topData97 {a b F : ℕ} (ha : 0<a) (hab : a<b) (hf : F∣b-a) :
    ∃ A : ℕ, 0<A ∧ A+step97 F b ≤ top97 F b ∧
      (F.gcd b)*A=a ∧ (F.gcd b)*top97 F b=b := by
  have hb := ha.trans hab
  have hg := Nat.gcd_pos_of_pos_right F hb
  have hd : F.gcd b ∣ a := by
    have := (Nat.gcd_dvd_left F b).trans hf
    exact (Nat.dvd_sub_iff_right hab.le (Nat.gcd_dvd_right F b)).mp this
  have he : F.gcd b*(a/F.gcd b)=a := Nat.mul_div_cancel' hd
  have hu : F.gcd b*top97 F b=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right F b)
  refine ⟨a/F.gcd b,Nat.pos_of_mul_pos_left (he.symm ▸ ha),?_,he,hu⟩
  apply Nat.le_of_mul_le_mul_left _ hg
  rw [Nat.mul_add,he,hu,step97,Nat.mul_div_cancel' (Nat.gcd_dvd_left F b)]
  have := Nat.le_of_dvd (by omega : 0<b-a) hf
  omega

theorem reducedJump97 {a b p : ℕ} (ha : 0<a) (hb : 0<b) :
    (part95 a b 1).factorization p = a.factorization p - b.factorization p := by
  unfold part95
  rw [pow_one,Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd ha.ne' hb.ne',Finsupp.tsub_apply,Finsupp.inf_apply]
  omega

theorem jumpGap97 {a b F : ℕ} (ha : 0<a) (hab : a<b) (hf : F∣b-a) :
    part95 a b 1 ≡ part95 b a 1 [MOD step97 F b] := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hb := ha.trans hab
  have hv := Nat.gcd_pos_of_pos_right F hb
  have hc : (step97 F b).Coprime (top97 F b) := Nat.coprime_div_gcd_div_gcd hv
  have hd : a.gcd b * (part95 b a 1 - part95 a b 1) = b-a := by
    unfold part95
    rw [pow_one,pow_one,Nat.gcd_comm b a,Nat.mul_sub,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  have hu : part95 a b 1 ≤ part95 b a 1 := by
    have : 0<b-a := by omega
    rw [←hd] at this
    have hpos := Nat.pos_of_mul_pos_left this
    omega
  apply (Nat.modEq_iff_dvd' hu).mpr
  apply hc.dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hv
  rw [←Nat.mul_assoc,show F.gcd b * top97 F b=b from Nat.mul_div_cancel' (Nat.gcd_dvd_right F b),
    show F.gcd b * step97 F b=F from Nat.mul_div_cancel' (Nat.gcd_dvd_left F b)]
  apply hf.trans
  rw [←hd]
  exact mul_dvd_mul_right (Nat.gcd_dvd_right a b) _

theorem jumpTop97 {a b F : ℕ} (ha : 0<a) (hab : a<b) (hf : F∣b-a)
    {p : ℕ} (hp : p.Prime) (hs : p∣a → p∣b) (hj : 0<jump97 a b p) :
    start97 F b p (jump97 a b p) := by
  obtain ⟨A,hA,hsize,he,hu⟩ := topData97 ha hab hf
  have hb := ha.trans hab
  have hg := Nat.gcd_pos_of_pos_right F hb
  have ht : 0<top97 F b := by omega
  have va : a.factorization p = (F.gcd b).factorization p + A.factorization p := by
    conv_lhs => rw [←he,Nat.factorization_mul hg.ne' hA.ne',Finsupp.add_apply]
  have vb : b.factorization p = (F.gcd b).factorization p + (top97 F b).factorization p := by
    conv_lhs => rw [←hu,Nat.factorization_mul hg.ne' ht.ne',Finsupp.add_apply]
  have hd : p∣b := by
    by_contra hn
    have := Nat.factorization_eq_zero_of_not_dvd hn
    have := Nat.factorization_eq_zero_of_not_dvd (mt hs hn)
    unfold jump97 at hj
    omega
  have hstep : ¬ p∣step97 F b := by
    intro hd'
    have hbc : (step97 F b).Coprime (top97 F b) := Nat.coprime_div_gcd_div_gcd hg
    have hzero := Nat.factorization_eq_zero_of_not_dvd
      (show ¬ p ∣ top97 F b from fun h => hp.ne_one (Nat.eq_one_of_dvd_coprimes hbc hd' h))
    have hg' : F.gcd b * step97 F b = F := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hdiv : step97 F b ∣ top97 F b - A := by
      apply Nat.dvd_of_mul_dvd_mul_left hg
      rw [hg',Nat.mul_sub,he,hu]
      exact hf
    have hzero' := Nat.factorization_eq_zero_of_not_dvd (show ¬ p ∣ A by
      intro h
      have hh := dvd_add h (hd'.trans hdiv)
      rw [Nat.add_sub_of_le (by omega : A≤top97 F b)] at hh
      exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hbc hd' hh))
    unfold jump97 at hj
    omega
  refine ⟨hp,hd,hstep,hj,?_⟩
  unfold jump97 at *
  rcases le_total (a.factorization p) (b.factorization p) with hl|hl
  · left
    exact (hp.pow_dvd_iff_le_factorization ht.ne').mpr (by omega)
  · right
    have hd' : p^(b.factorization p - a.factorization p +
        (a.factorization p - b.factorization p) + (top97 F b).factorization p) ∣ A :=
      (hp.pow_dvd_iff_le_factorization hA.ne').mpr (by omega)
    exact (Nat.add_le_add_right (Nat.le_of_dvd hA hd') _).trans hsize

end Stage97
