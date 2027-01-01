import FlipElim99

/-! Three simultaneous divisibilities for opposite endpoint powers. -/
namespace Stage99
set_option maxHeartbeats 1500000

def flipIndex99 (a b c d u v : ℕ) :=
  Nat.gcd (diffFlip99 ((u+1)*a) b) (diffFlip99 ((v+1)*d) c)

theorem flipOrder99 {A B a b c d u v : ℕ} (hA : Odd A) (hB : Odd B)
    (ha : Odd a) (hb : Odd b)
    (he : A^a+1=2^v*B^c) (hf : B^d=2^u*A^b+1) :
    A^(min a b) ∣ 2^(v*d)-1 ∧ B^(min c d) ∣ 2^(u*a)-1 ∧
    Nat.gcd (2*A^a+1) (2*B^d-1) ∣ 2^(flipIndex99 a b c d u v)-1 := by
  refine ⟨?_,?_,?_⟩
  · have h : 2^v*B^c ≡ 1 [MOD A^(min a b)] := by
      rw [←he]
      exact (Nat.modEq_iff_dvd' (show 1≤A^a+1 by omega)).mpr
        (by rw [Nat.add_sub_cancel]; exact pow_dvd_pow _ (min_le_left _ _)) |>.symm
    have h' : 2^0*B^d ≡ 1 [MOD A^(min a b)] := by
      rw [pow_zero,one_mul,hf]
      exact (Nat.modEq_iff_dvd' (show 1≤2^u*A^b+1 by omega)).mpr
        (by rw [Nat.add_sub_cancel]; exact dvd_mul_of_dvd_right (pow_dvd_pow _ (min_le_right _ _)) _) |>.symm
    simpa [diffFlip99] using flipPlus99 (hA.pow) h h'
  · have h : B^(min c d) ∣ 2^u*A^b+1 := by
      rw [←hf]; exact pow_dvd_pow _ (min_le_right _ _)
    have h' : B^(min c d) ∣ 2^0*A^a+1 := by
      rw [pow_zero,one_mul,he]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (min_le_left _ _)) _
    simpa [diffFlip99] using flipMinus99 hB.pow hb ha h h'
  let G := Nat.gcd (2*A^a+1) (2*B^d-1)
  have hc : G∣2*A^a+1 := Nat.gcd_dvd_left _ _
  have hd : G∣2*B^d-1 := Nat.gcd_dvd_right _ _
  have hg : Odd G := Nat.odd_iff.mpr (by
    by_contra hn
    have := (show 2∣G by omega).trans hc
    omega)
  have h1 : G∣2^(u+1)*A^b+1 := by
    rw [hf] at hd
    rw [pow_succ',mul_assoc]
    rwa [show 2*(2^u*A^b+1)-1=2*(2^u*A^b)+1 by omega] at hd
  have h2 : G∣2^1*A^a+1 := by rwa [pow_one]
  have h3 : 2^(v+1)*B^c ≡ 1 [MOD G] := by
    rw [pow_succ',mul_assoc,←he]
    exact (Nat.modEq_iff_dvd' (show 1≤2*(A^a+1) by omega)).mpr
      (by rw [show 2*(A^a+1)-1=2*A^a+1 by omega]; exact hc) |>.symm
  have h4 : 2^1*B^d ≡ 1 [MOD G] := by
    rw [pow_one]
    rw [hf] at hd ⊢
    exact (Nat.modEq_iff_dvd' (by omega)).mpr hd |>.symm
  unfold flipIndex99
  rw [←Nat.pow_sub_one_gcd_pow_sub_one]
  exact Nat.dvd_gcd (by simpa only [one_mul] using flipMinus99 hg hb ha h1 h2)
    (by simpa only [one_mul] using flipPlus99 hg h3 h4)

theorem flipIndexPos99 {A B a b c d u v : ℕ}
    (hA : 1<A) (hB : 1<B) (hu : 0<u) (hv : 0<v)
    (he : A^a+1=2^v*B^c) (hf : B^d=2^u*A^b+1) :
    0<flipIndex99 a b c d u v := by
  have hh : b<a ∨ c<d := by
    by_contra! h
    have h1 := Nat.pow_le_pow_right (by omega : 0<A) h.1
    have h2 := Nat.pow_le_pow_right (by omega : 0<B) h.2
    have h3 := Nat.mul_le_mul_right (A^b) (Nat.one_lt_pow hu.ne' (by decide : 1<2))
    have h4 := Nat.mul_le_mul_right (B^c) (Nat.one_lt_pow hv.ne' (by decide : 1<2))
    have h5 : 0<A^a := by positivity
    omega
  unfold flipIndex99 diffFlip99
  rcases hh with h|h
  · apply Nat.gcd_pos_of_pos_left
    have := Nat.le_mul_of_pos_left a (show 0<u+1 by omega)
    omega
  apply Nat.gcd_pos_of_pos_right
  have := Nat.le_mul_of_pos_left d (show 0<v+1 by omega)
  omega

end Stage99
