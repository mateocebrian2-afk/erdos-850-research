import Even100
import Candidates100
import Mathlib.FieldTheory.Finite.Basic

/-! Four Fermat primes suffice for the residual bounded-index case. -/
namespace Stage100
open Stage99
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

private abbrev test (J t p : ℕ) := J % p = 0 ∨ (2^t*J) % p = 1

private theorem residue {A B c d u v p : ℕ} (hc : 0<c)
    (hf : B^d=2^u*A^1+1) (he : A^1+1=2^v*B^c)
    (hp : p.Prime) (hp2 : 2<p) (hd : p-1∣d) (ht : 2^16 ≡ 1 [MOD p]) :
    test (B^c) (v%16) p := by
  by_cases hb : p ∣ B
  · exact Or.inl (Nat.mod_eq_zero_of_dvd (dvd_pow hb hc.ne'))
  have h := Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr hb).symm
  rw [Nat.totient_prime hp] at h
  have hz : B^d ≡ 1 [MOD p] := by
    obtain ⟨r,hr⟩ := hd
    rw [hr,pow_mul]
    simpa only [one_pow] using h.pow r
  rw [hf] at hz
  have hdiv : p∣2^u*A^1 := by
    have := (Nat.modEq_iff_dvd' (show 1≤2^u*A^1+1 by omega)).mp hz.symm
    rwa [Nat.add_sub_cancel] at this
  have hA := ((hp.coprime_iff_not_dvd.mpr
    (show ¬ p∣2 from fun h => (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) h))).pow_right u
      ).dvd_of_dvd_mul_left hdiv
  have hm : 2^v*B^c ≡ 1 [MOD p] := by
    rw [←he]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hA).add_right 1
  have hred : 2^(v%16) ≡ 2^v [MOD p] := by
    have h' := (ht.pow (v/16)).mul_right (2^(v%16))
    rw [one_pow,one_mul,←pow_mul,←pow_add,Nat.div_add_mod] at h'
    exact h'.symm
  exact Or.inr (Eq.trans ((hred.mul_right (B^c)).trans hm) (Nat.mod_eq_of_lt hp.one_lt))

private theorem rejectSmall (t : Fin 16) :
    ¬ ((test 73 t 3 ∧ test 73 t 5 ∧ test 73 t 17) ∨
       (test 89 t 3 ∧ test 89 t 5 ∧ test 89 t 17)) := by
  revert t
  decide

private theorem rejectLarge (t : Fin 16) (J : ℕ)
    (hj : J∈([4681,1057,217,4161,513,2049,8193] : List ℕ)) :
    ¬ (test J t 3 ∧ test J t 5 ∧ test J t 17 ∧ test J t 257) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert t <;> decide


private theorem balance {J s e u : ℕ} (hj : 1<J) (hu : 2≤u)
    (hk : J∣2^u-1) (hs : 2^s∣J-1) (he : u=s+e) : s≤e := by
  obtain ⟨q,hq⟩ := hk
  have hp := Nat.one_lt_pow (by omega : u≠0) (by decide : 1<2)
  have hprod : 2^u=J*q+1 := by omega
  have hq' : 2^s≤q+1 := by
    apply Nat.le_of_dvd (by omega)
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left hs q)).mp
    rw [show (J-1)*q+(q+1)=2^u by
      rw [hprod,Nat.sub_mul,one_mul]
      have := Nat.le_mul_of_pos_left q (by omega : 0<J)
      omega]
    exact pow_dvd_pow _ (by omega)
  have hlo := Nat.le_of_dvd (show 0<J-1 by omega) hs
  have hle : s+s≤u := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [pow_add,hprod]
    nlinarith only [Nat.mul_le_mul_right q (show 2^s+1≤J by omega),
      Nat.mul_le_mul_left (2^s+1) hq']
  omega

theorem fermat100 {A B c d u v : ℕ} (hA : Odd A) (hB : 1<B) (h4 : B%4=1)
    (hd : 2≤d) (hd' : d<2^14) (hc : 0<c) (hu : 2≤u)
    (hf : B^d=2^u*A^1+1) (hk : B^c ∣ 2^u-1) (he : A^1+1=2^v*B^c)
    (hg : 8≤Stage99.flipIndex99 1 1 c d u v) (hcd : Nat.Coprime c d) : False := by
  let s := (B-1).factorization 2
  let e := d.factorization 2
  let g := flipIndex99 1 1 c d u v
  have hv : u=s+e := (smallBase100 hA hB h4 hd hf).2.2
  have hj : 1<B^c := Nat.one_lt_pow hc.ne' hB
  have hj4 : B^c%4=1 := by rw [Nat.pow_mod,h4,one_pow]; decide
  have hs : 2^s∣B^c-1 := by
    have hdiv : 2^s∣B-1 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : B-1≠0)).mpr le_rfl
    have hm := ((Nat.modEq_iff_dvd' hB.le).mpr hdiv).pow c
    rw [one_pow] at hm
    exact (Nat.modEq_iff_dvd' hj.le).mp hm
  have hse := balance hj hu hk hs hv
  have hpow : 2^e∣d :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : d≠0)).mpr le_rfl
  have he13 : e<14 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.le_of_dvd (by omega) hpow).trans_lt hd')
  have hp : 2^(u-13)∣B^c-1 := (pow_dvd_pow _ (by omega : u-13≤s)).trans hs
  have ht : g∣u := by
    have hh : g ∣ diffFlip99 ((u+1)*1) 1 := Nat.gcd_dvd_left _ _
    rwa [show diffFlip99 ((u+1)*1) 1=u by unfold diffFlip99; omega] at hh
  have ho : Odd g := by
    have hd4 := (even100 hA hB h4 hd hc hu hf hk).1
    have hodd : ¬2∣c := by
      intro h
      have hh := Nat.dvd_gcd h (show 2∣d by omega)
      rw [hcd.gcd_eq_one] at hh
      omega
    have hg' : g∣diffFlip99 ((v+1)*d) c := Nat.gcd_dvd_right _ _
    apply Nat.odd_iff.mpr
    by_contra hn
    have hh := (show 2∣g by omega).trans hg'
    have h2 := dvd_mul_of_dvd_right (show 2∣d by omega) (v+1)
    unfold diffFlip99 at hh
    omega
  have hcases := candidates100 hj hj4 (by omega : u≤27) hg ho ht hu hk hp
  have hu9 : 9≤u := by rcases hcases with h|h|h <;> omega
  have h16 : 16∣d := (pow_dvd_pow 2 (show 4≤e by omega)).trans hpow
  have h3 := residue hc hf he (p:=3) (by decide) (by decide) (by omega) (by decide)
  have h5 := residue hc hf he (p:=5) (by decide) (by decide) (by omega) (by decide)
  have h17 := residue hc hf he (p:=17) (by decide) (by decide) (by omega) (by decide)
  let t : Fin 16 := ⟨v%16,Nat.mod_lt _ (by decide)⟩
  rcases hcases with h|h|h
  · rw [h.2] at h3 h5 h17
    exact rejectSmall t (Or.inl ⟨h3,h5,h17⟩)
  · rw [h.2] at h3 h5 h17
    exact rejectSmall t (Or.inr ⟨h3,h5,h17⟩)
  have h256 : 256∣d := (pow_dvd_pow 2 (show 8≤e by omega)).trans hpow
  have h257 := residue hc hf he (p:=257) (by decide) (by decide) h256 (by decide)
  exact rejectLarge t _ h.2 ⟨h3,h5,h17,h257⟩

end Stage100
