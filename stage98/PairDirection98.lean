import PairSigns98

/-! Test a changed prime by the parity of the local power of two alone. -/
namespace Stage98
open Stage95 Stage96 Stage97
open scoped NumberTheorySymbols
set_option maxHeartbeats 1500000

def dyadic98 (a b p : ℕ) := J(2 | p)^((a.factorization 2 - b.factorization 2)%2)

private theorem quietParity {a b p : ℕ} (ha : 0<a) (hb : 0<b)
    (hquiet : ¬∃ r : ℕ, r.Prime ∧ r≠2 ∧ (a*b).factorization r % 2 = 1)
    (hp : p.Prime) (hp2 : p≠2)
    (hv : a.factorization p < b.factorization p) :
    p ∣ part95 b a 1 ∧ J(part95 a b 1 | p) = dyadic98 a b p := by
  constructor
  · rw [hp.dvd_iff_one_le_factorization (partPos95 hb _ _).ne',reducedJump97 hb ha]
    omega
  have hd : ¬p∣part95 a b 1 := by
    rw [hp.dvd_iff_one_le_factorization (partPos95 ha _ _).ne',reducedJump97 ha hb]
    omega
  let e := (a.factorization 2 - b.factorization 2)%2
  have ht : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (fun h =>
    hp2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one))
  have hc : (↑(part95 a b 1 * 2^e:ℕ):ℤ).gcd ↑p = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact ((hp.coprime_iff_not_dvd.mpr hd).mul_right (ht.pow_right _)).symm.gcd_eq_one
  have h : J(↑(part95 a b 1 * 2^e:ℕ) | p) = 1 := by
    refine (jacobiSym.eq_one_or_neg_one hc).resolve_right (fun hs => ?_)
    obtain ⟨r,hr,_,hrv⟩ := negativeFactor98 (Nat.mul_pos (partPos95 ha _ _) (by positivity)) hs
    rw [Nat.factorization_mul (partPos95 ha _ _).ne' (by positivity),
        Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
        reducedJump97 ha hb] at hrv
    by_cases hr2 : r=2
    · subst r
      rw [Nat.prime_two.factorization_self,mul_one] at hrv
      unfold e at hrv
      omega
    rw [Nat.Prime.factorization Nat.prime_two,Finsupp.single_eq_of_ne hr2,mul_zero] at hrv
    apply hquiet
    refine ⟨r,hr,hr2,?_⟩
    rw [Nat.factorization_mul ha.ne' hb.ne',Finsupp.add_apply]
    omega
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,jacobiSym.mul_left,jacobiSym.pow_left] at h
  change J(part95 a b 1 | p) = J(2 | p)^e
  have ht' : (2:ℤ).gcd ↑p = 1 := by exact ht.symm.gcd_eq_one
  rcases jacobiSym.eq_one_or_neg_one ht' with h2|h2
  · rw [h2,one_pow,mul_one] at h
    rwa [h2,one_pow]
  rcases (show e=0 ∨ e=1 by unfold e; omega) with he|he <;> simp [h2,he] at h ⊢ <;> omega

/-- At a quiet position i the test does not require the odd parts of n_i or d_i.
The sign uses just epsilon, t, the direction and the parity of the dyadic jump. -/
theorem signedDirection98 {x y m i j k p : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=m*upperRad95 y)
    (hi : i≤2) (hj : j≤2) (hk : k≤2) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (hqi : ¬oddChange97 x y i) (hqj : ¬oddChange97 x y j)
    (hp : p.Prime) (hp2 : p≠2) (hd : p∣x+i) (hg : p∣y-x)
    (hdir : ((x+i).factorization p < (y+i).factorization p ∧
              J(↑(edge96 x * reducedStep96 x y m : ℕ)*((j:ℤ)-i)*((k:ℤ)-i)*(-1) | p)
                * dyadic98 (x+i) (y+i) p = -1) ∨
            ((y+i).factorization p < (x+i).factorization p ∧
              J(↑(edge96 x * reducedStep96 x y m : ℕ)*((j:ℤ)-i)*((k:ℤ)-i) | p)
                * dyadic98 (y+i) (x+i) p = -1)) :
    opposite98 x y k p := by
  have ha : 0<x+i := by omega
  have hb : 0<y+i := by omega
  have heq : localStep97 x y i + part95 (x+i) (y+i) 1 = part95 (y+i) (x+i) 1 := by
    apply Nat.sub_add_cancel
    unfold part95
    rw [pow_one,pow_one,Nat.gcd_comm (y+i)]
    exact Nat.div_le_div_right (by omega)
  have no : ¬ opposite98 x y j p := by
    rintro ⟨q,r,hq,hr,hn,_,_,_,_,hv,hw⟩
    by_cases h : q=2
    · exact hqj ⟨r,hr,by omega,hw⟩
    exact hqj ⟨q,hq,h,hv⟩
  apply Or.resolve_left _ no
  apply signed98 hx hxy hm hi hj hk hij hik hjk hp (by omega) hd hg
  simp only [Nat.cast_mul,jacobiSym.mul_left] at hdir ⊢
  rcases hdir with ⟨hv,ht⟩|⟨hv,ht⟩
  · obtain ⟨hdv,hv'⟩ := quietParity ha hb hqi hp hp2 hv
    have hh : (↑(localStep97 x y i) : ℤ) ≡ -(↑(part95 (x+i) (y+i) 1):ℤ) [ZMOD p] := by
      rw [Int.modEq_iff_dvd,show -(↑(part95 (x+i) (y+i) 1):ℤ)-↑(localStep97 x y i) =
         -(↑(part95 (y+i) (x+i) 1):ℤ) by omega]
      exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hdv)
    rw [jacobiSym.mod_left' hh, ← neg_one_mul, jacobiSym.mul_left,hv']
    convert ht using 1; ring
  · have hq : ¬∃ r : ℕ, r.Prime ∧ r≠2 ∧ ((y+i)*(x+i)).factorization r % 2 = 1 := by
      rw [Nat.mul_comm]; exact hqi
    obtain ⟨hdv,hv'⟩ := quietParity hb ha hq hp hp2 hv
    have hh : (↑(localStep97 x y i) : ℤ) ≡ ↑(part95 (y+i) (x+i) 1) [ZMOD p] := by
      rw [Int.modEq_iff_dvd,show (↑(part95 (y+i) (x+i) 1):ℤ)-↑(localStep97 x y i) =
         (↑(part95 (x+i) (y+i) 1):ℤ) by omega]
      exact Int.natCast_dvd_natCast.mpr hdv
    rw [jacobiSym.mod_left' hh,hv']
    convert ht using 1; ring

end Stage98
