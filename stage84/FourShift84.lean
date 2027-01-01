import Four84

namespace Stage84
open Cubic850

/-- The shift 4 modulo 8 forces c=4. In particular shifts 20 and 28
    modulo 32 are impossible for all admissible b in the cubic branch. -/
theorem fourShift84 {p q a b c d t r : ℕ}
    (H : (p,q,a,b,c,d,t,3,r) ∈ Family850) (ht : (t-3)%8=4) :
    c=4 ∧ p%8=5 ∧ ((a=5 ∧ (t-3)%32=12) ∨ (7≤a ∧ (t-3)%32=4)) := by
  have hc4 : c=4 := by
    obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,htu,hx,hy⟩ := H
    obtain ⟨hr1,_,_,_,_,_,ha5,_,htwo,_⟩ :=
      positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho htu hx hy
    have hc5 : c<5 := by
      by_contra! h
      have h8 : 8∣t-3 := (Nat.pow_dvd_pow 2 (show 3≤min a c-2 by omega)).trans htwo
      omega
    by_contra hne
    have hc3 : c=3 := by omega
    rw [hr1,pow_one] at hx
    have he : 3^(t-3)*(2^a*p^b+1)^3=8*p^d+1 := by
      rw [hx,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel (by omega),←hy,hc3]
      rfl
    have h3 : 3^(t-3) ≡ 1 [MOD 16] := by
      obtain ⟨s,hs⟩ := (show 4∣t-3 by omega)
      rw [hs,pow_mul]
      simpa only [one_pow] using (show 3^4 ≡ 1 [MOD 16] by decide).pow s
    have hY : 2^a*p^b+1 ≡ 1 [MOD 16] := by
      apply Nat.ModEq.symm
      rw [Nat.modEq_iff_dvd' (Nat.le_add_left 1 _),Nat.add_sub_cancel]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 4≤a by omega)) _
    have hh := h3.mul (hY.pow 3)
    rw [he,one_pow,mul_one] at hh
    have hpodd := hp.odd_of_ne_two (by omega)
    have hh' : 8*p^d+1 ≡ 9 [MOD 16] :=
      ((show p^d ≡ 1 [MOD 2] from Nat.odd_iff.mp hpodd.pow).mul_left' 8).add_right 1
    exact (by decide : ¬9 ≡ 1 [MOD 16]) (hh'.symm.trans hh)
  subst c
  exact ⟨rfl,four84 H⟩

theorem noTwentyOrTwentyEight84 {p q a b c d t r : ℕ}
    (H : (p,q,a,b,c,d,t,3,r) ∈ Family850) :
    (t-3)%32≠20 ∧ (t-3)%32≠28 := by
  by_cases ht : (t-3)%8=4
  · have := fourShift84 H ht
    omega
  · omega

end Stage84
#print axioms Stage84.fourShift84
#print axioms Stage84.noTwentyOrTwentyEight84
