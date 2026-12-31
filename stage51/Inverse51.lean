import Std
namespace Stage51

/-- The linear log equation has precisely the residue used by the verifier.
    Inverse validity is a small explicit checked premise. -/
theorem inverseClass (S inv w i G : Nat) (hG : 0<G)
    (hinv : (S*inv)%G=1%G) (hzero : (S*i+w)%G=0) :
    i%G=(G-((w%G)*inv)%G)%G := by
  by_cases h1 : G=1
  · subst G
    simp [Nat.mod_one]
  · have hG1 : 1<G := by omega
    have H0 : (inv*(S*i+w))%G=0 := by
      rw [Nat.mul_mod,hzero,Nat.mul_zero,Nat.zero_mod]
    have H1 : ((S*inv)*i+w*inv)%G=0 := by
      rw [show (S*inv)*i+w*inv=inv*(S*i+w) by
        rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm inv S,Nat.mul_comm inv w]]
      exact H0
    have hSi : ((S*inv)*i)%G=i%G := by
      rw [Nat.mul_mod,hinv,Nat.mod_eq_of_lt hG1,Nat.one_mul,Nat.mod_mod]
    have hWi : (w*inv)%G=(w%G*inv)%G := (Nat.mod_mul_mod w inv G).symm
    rw [Nat.add_mod,hSi,hWi] at H1
    let x := i%G
    let y := (w%G*inv)%G
    change (x+y)%G=0 at H1
    have hx : x<G := Nat.mod_lt _ hG
    have hy : y<G := Nat.mod_lt _ hG
    change x=(G-y)%G
    by_cases hlt : x+y<G
    · rw [Nat.mod_eq_of_lt hlt] at H1
      have hx0 : x=0 := by omega
      have hy0 : y=0 := by omega
      simp [hx0,hy0,Nat.mod_self]
    · have hge : G≤x+y := by omega
      have hd : x+y-G<G := by omega
      rw [Nat.mod_eq_sub_mod hge,Nat.mod_eq_of_lt hd] at H1
      have he : G-y=x := by omega
      rw [he,Nat.mod_eq_of_lt hx]

theorem inverseOnGcd (A S inv L : Nat)
    (hinv : (S*inv)%A=1%A) :
    (S*inv)%(Nat.gcd A L)=1%(Nat.gcd A L) := by
  let G := Nat.gcd A L
  have hd : G∣A := Nat.gcd_dvd_left _ _
  have h := congrArg (fun x => x%G) hinv
  change (S*inv%A)%G=(1%A)%G at h
  rw [Nat.mod_mod_of_dvd _ hd,Nat.mod_mod_of_dvd _ hd] at h
  exact h

end Stage51
#print axioms Stage51.inverseClass

#print axioms Stage51.inverseOnGcd
