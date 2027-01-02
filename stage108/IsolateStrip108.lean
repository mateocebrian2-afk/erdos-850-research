import OddBase108
import Threshold107

/-! Isolate a relation supported on the part of T+1 away from 3. -/
namespace Stage108
open Stage107
set_option maxHeartbeats 2400000

private theorem cancel108 {a b c d : ℕ} (h : a*b=c*d)
    (had : a.Coprime d) (hcb : c.Coprime b) (ha : 0<a) :
    a=c ∧ b=d := by
  have he : a=c := by
    apply Nat.dvd_antisymm
    · exact had.dvd_of_dvd_mul_right (by rw [←h]; exact dvd_mul_right _ _)
    exact hcb.dvd_of_dvd_mul_right (by rw [h]; exact dvd_mul_right _ _)
  rw [←he] at h
  exact ⟨he,Nat.eq_of_mul_eq_mul_left ha h⟩

private theorem coprime108 {a e b : ℕ}
    (hs : ∀ p : ℕ, p.Prime → p∣a → p∣e)
    (hc : e.Coprime b) : a.Coprime b := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpb
  have hh := Nat.dvd_gcd (hs p hp hpa) hpb
  rw [hc.gcd_eq_one] at hh
  exact hp.not_dvd_one hh

theorem isolateStrip108 {A C E B K J M a c : ℕ} (ha : 1<A) (hc : 1<C) (hb : 1<B)
    (hk : 1<K) (hj : 1<J) (hm : 0<M) (he : E=3*M)
    (hac : A.Coprime C) (hmK : M.Coprime K) (hmJ : M.Coprime J)
    (hkJ : K.Coprime J) (h3 : 3∣K)
    (hsA : ∀ p : ℕ, p.Prime → p∣A → p∣M)
    (hsC : ∀ p : ℕ, p.Prime → p∣C → p∣M)
    (hsB : ∀ p : ℕ, p.Prime → p∣B → p∣K)
    (hr : ∀ l m v w : ℕ, B^l*K^m=B^v*K^w → l=v ∧ m=w)
    (hn : ¬freeSix107 (3^a*A) (3^c*C) E B K J) :
    ∃ m n d : ℕ, 0<d ∧ A^m*C^n=M^d := by
  by_contra hn'
  apply hn
  intro i j k l m n r s u v w z h
  have left (i j k : ℕ) {d : ℕ} (hh : M.Coprime d) :
      (A^i*C^j*M^k).Coprime d :=
    (((coprime108 hsA hh).pow_left i).mul_left
      ((coprime108 hsC hh).pow_left j)).mul_left (hh.pow_left k)
  have right (l m k : ℕ) {d : ℕ} (hh : K.Coprime d) :
      (B^l*K^m*3^k).Coprime d :=
    (((coprime108 hsB hh).pow_left l).mul_left (hh.pow_left m)).mul_left
      ((hh.of_dvd_left h3).pow_left k)
  have hh : (A^i*C^j*M^k)*(B^l*K^m*3^(a*i+c*j+k)*J^n)=(A^r*C^s*M^u)*(B^v*K^w*3^(a*r+c*s+u)*J^z) := by
    rw [he] at h
    simp only [mul_pow] at h
    simp only [pow_add,pow_mul]
    convert h using 1 <;> ring
  obtain ⟨hl,hd⟩ := cancel108 hh (left _ _ _ ((right _ _ _ hmK.symm).symm.mul_right
    (hmJ.pow_right z))) (left _ _ _ ((right _ _ _ hmK.symm).symm.mul_right (hmJ.pow_right n)))
    (by positivity)
  have hku : k=u := by
    rcases lt_trichotomy k u with h'|h'|h'
    · exact (hn' (splitRelation108 ha hc hm hac h' hl.symm)).elim
    · exact h'
    exact (hn' (splitRelation108 ha hc hm hac h' hl)).elim
  subst u
  obtain ⟨ha',hc'⟩ := cancel108 (Nat.eq_of_mul_eq_mul_right (by positivity : 0<M^k) hl)
    (hac.pow i s) (hac.pow r j) (by positivity)
  have hi := (Nat.pow_right_inj ha).mp ha'
  have hj' := (Nat.pow_right_inj hc).mp hc'
  subst r
  subst s
  obtain ⟨hbc,hJ⟩ := cancel108 hd (right _ _ _ (hkJ.pow_right z))
    (right _ _ _ (hkJ.pow_right n)) (by positivity)
  obtain ⟨hb',hk'⟩ := hr _ _ _ _ (Nat.eq_of_mul_eq_mul_right (by positivity : 0<3^(a*i+c*j+k)) hbc)
  exact ⟨(Nat.pow_right_inj ha).mp ha',(Nat.pow_right_inj hc).mp hc',rfl,hb',hk',
    (Nat.pow_right_inj hj).mp hJ⟩
end Stage108
