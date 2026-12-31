import Lift51
namespace Stage51

/-- Exact correctness of the square-and-multiply routine used by the direct
    modular checker. This is a general Lean proof, not a random test. -/
theorem mpowCorrect (l x n : Nat) : mpow l x n=x^n%l := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n=0
    · subst n
      simp [mpow]
    · have hlt : n/2<n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      have h := ih (n/2) hlt
      rw [mpow,if_neg hn,h]
      have hmod := Nat.mod_add_div n 2
      have hsmall := Nat.mod_lt n (by decide : 0<2)
      have hs : ((x^(n/2)%l)*(x^(n/2)%l))%l=(x^(n/2)*x^(n/2))%l :=
        (Nat.mul_mod _ _ _).symm
      by_cases he : n%2=0
      · rw [if_pos he,hs,←Nat.pow_add]
        have hn' : n/2+n/2=n := by omega
        rw [hn']
      · rw [if_neg he]
        have hn' : n/2+n/2+1=n := by omega
        calc
          _ = (((x^(n/2)%l)*(x^(n/2)%l))%l*(x%l))%l := by
            rw [Nat.mul_mod, Nat.mod_mod]
          _ = ((x^(n/2)*x^(n/2))*x)%l := by rw [hs,←Nat.mul_mod]
          _ = x^n%l := by rw [←Nat.pow_add,←Nat.pow_succ,show (n/2+n/2).succ=n by omega]

/-- If one index satisfies the direct orbit equality, the checker accepts it. -/
theorem directOrbitWitness (c : Case) (T : Direct) (j e i : Nat)
    (hi : i<T.N)
    (h :
      let a := (T.G-((j%T.G)*T.inv)%T.G)%T.G
      let x := mpow T.l 2 a * mpow T.l T.step i % T.l
      let y := (mpow T.l 3 (e%(T.l-1))*mpow T.l (x+1) c.u+T.l-1)%T.l
      x != T.l-1 && y != 0 &&
      mpow T.l y (c.A%(T.l-1)) == mpow T.l 2 (j%(T.l-1))*mpow T.l x (c.S%(T.l-1))%T.l = true) :
    directOK c T j e=true := by
  unfold directOK
  exact anyBelowWitness _ T.N i hi h

end Stage51
#print axioms Stage51.mpowCorrect
#print axioms Stage51.directOrbitWitness
