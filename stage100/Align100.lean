import Direction100

/-! No external Diophantine input is needed for alignment. -/
namespace Stage100
open Stage95 Stage96 Stage98 Stage99
set_option maxHeartbeats 1500000

theorem aligned100 {X Y A B a b c d u v : ℕ}
    (hA : 1<A) (hB : 1<B) (oA : Odd A) (h4 : B%4=1)
    (oa : Odd a) (ob : Odd b) (hd : 2≤d) (hdA : d<A) (hu : 2≤u)
    (hcd : Nat.Coprime c d)
    (he : A^a+1=2^v*B^c) (hf : B^d=2^u*A^b+1)
    (ht : 2^v<A)
    (ex : X=2*A^a) (ey : Y=2^(u+1)*A^b) (ex2 : X+2=2^(v+1)*B^c) (ey2 : Y+2=2*B^d) :
    (X<Y ∧ a≤b ∧ c<d ∧ X∣Y ∧ X+2=2^v*Nat.gcd (X+2) (Y+2)) ∨
    (Y<X ∧ b<a ∧ d<c ∧ Y+2∣X+2 ∧ Y=2^u*Nat.gcd Y X) := by
  have oB := Nat.odd_iff.mpr (by omega : B%2=1)
  rcases le_or_gt a b with h|h
  · have hl : A^a < 2^u*A^b := by
      exact (Nat.pow_le_pow_right (by omega) h).trans_lt
        (by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow (by omega : u≠0) (by decide : 1<2)) (by positivity : 0<A^b))
    have hc : c<d := by
      apply (Nat.pow_lt_pow_iff_right hB).mp
      have := Nat.le_mul_of_pos_left (B^c) (by positivity : 0<2^v)
      omega
    refine .inl ⟨?_,h,hc,?_,?_⟩
    · rw [ex,ey,pow_succ',mul_assoc]
      omega
    · rw [ex,ey,pow_succ',mul_assoc]
      exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right (pow_dvd_pow _ h) _)
    rw [ex2,ey2,Nat.gcd_comm,sideGcd99 oB,min_eq_right hc.le,pow_succ]
    ring
  have hl : c>d := by
    have hc : d≤c := by
      by_contra! hlt
      have hgap : b+1≤a-1 := by
        have := Nat.odd_iff.mp oa
        have := Nat.odd_iff.mp ob
        omega
      have hh := Nat.pow_le_pow_right (by omega : 0<B) (by omega : c≤d-1)
      have hr := (smallBase100 oA hB h4 hd hf).2.1
      have hk : d*A^b ≤ A^(a-1) := by
        exact (Nat.mul_le_mul_right _ hdA.le).trans (by
          rw [←pow_succ']
          exact Nat.pow_le_pow_right (by omega) hgap)
      have ht' := Nat.mul_le_mul ht.le (hh.trans (hr.trans hk))
      rw [←pow_succ',Nat.sub_add_cancel oa.pos] at ht'
      omega
    have hh := hcd.gcd_eq_one
    by_contra! hn
    rw [show c=d by omega,Nat.gcd_self] at hh
    omega
  refine .inr ⟨?_,h,hl,?_,?_⟩
  · have := Nat.pow_lt_pow_right hB hl
    have := Nat.le_mul_of_pos_left (B^c) (by positivity : 0<2^v)
    omega
  · rw [ex2,ey2,pow_succ',mul_assoc]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right (pow_dvd_pow _ hl.le) _)
  rw [ex,ey,Nat.gcd_comm,sideGcd99 oA,min_eq_right h.le,pow_succ]
  ring
end Stage100
