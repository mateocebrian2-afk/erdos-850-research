import RankOdd99

/-! Two controls for the distinction between rank and support. -/
namespace Stage99
open Stage98
set_option maxHeartbeats 1500000

theorem near99 :
    relation99 78 1248 ∧ Nat.gcd 79 1249=1 ∧ ¬same98 79 1249 := by
  refine ⟨⟨15,0,0,0,16,0,0,15,0,0,0,4,by decide⟩,by decide,?_⟩
  intro h
  exact (by decide : ¬79∣1249) ((h 79 (by decide)).mp (dvd_refl _))

private theorem exactVal {n p k : ℕ} (hn : 0<n) (hp : p.Prime)
    (h : p^k∣n) (h' : ¬p^(k+1)∣n) : n.factorization p=k := by
  rw [hp.pow_dvd_iff_le_factorization hn.ne'] at h h'
  omega

/-- All six entries are independent despite the determinant identities.
The upper radical does not divide the gap in this control. -/
theorem control99 :
    adjacent98 5 425=14 ∧ adjacent98 6 426=10 ∧ ¬relation99 5 425 ∧
    ¬same98 5 425 := by
  refine ⟨by decide,by decide,?_,?_⟩
  · rintro ⟨a,b,c,d,e,f,A,B,C,D,E,F,h,hn⟩
    have vals (p : ℕ) := congrArg (fun z : ℕ => z.factorization p) h
    simp (disch := positivity) only [sixProduct98, Nat.factorization_mul,
      Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at vals
    have v (p : ℕ) :
        a*(5:ℕ).factorization p + b*(425:ℕ).factorization p +
        c*(6:ℕ).factorization p + d*(426:ℕ).factorization p +
        e*(7:ℕ).factorization p + f*(427:ℕ).factorization p =
        A*(5:ℕ).factorization p + B*(425:ℕ).factorization p +
        C*(6:ℕ).factorization p + D*(426:ℕ).factorization p +
        E*(7:ℕ).factorization p + F*(427:ℕ).factorization p := vals p
    have v17 := v 17
    rw [exactVal (n:=5) (p:=17) (k:=0) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=425) (p:=17) (k:=1) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=6) (p:=17) (k:=0) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=426) (p:=17) (k:=0) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=7) (p:=17) (k:=0) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=427) (p:=17) (k:=0) (by decide) (by decide) (by decide) (by decide)] at v17
    have v71 := v 71
    rw [exactVal (n:=5) (p:=71) (k:=0) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=425) (p:=71) (k:=0) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=6) (p:=71) (k:=0) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=426) (p:=71) (k:=1) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=7) (p:=71) (k:=0) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=427) (p:=71) (k:=0) (by decide) (by decide) (by decide) (by decide)] at v71
    have v61 := v 61
    rw [exactVal (n:=5) (p:=61) (k:=0) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=425) (p:=61) (k:=0) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=6) (p:=61) (k:=0) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=426) (p:=61) (k:=0) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=7) (p:=61) (k:=0) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=427) (p:=61) (k:=1) (by decide) (by decide) (by decide) (by decide)] at v61
    have v5 := v 5
    rw [exactVal (n:=5) (p:=5) (k:=1) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=425) (p:=5) (k:=2) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=6) (p:=5) (k:=0) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=426) (p:=5) (k:=0) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=7) (p:=5) (k:=0) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=427) (p:=5) (k:=0) (by decide) (by decide) (by decide) (by decide)] at v5
    have v2 := v 2
    rw [exactVal (n:=5) (p:=2) (k:=0) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=425) (p:=2) (k:=0) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=6) (p:=2) (k:=1) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=426) (p:=2) (k:=1) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=7) (p:=2) (k:=0) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=427) (p:=2) (k:=0) (by decide) (by decide) (by decide) (by decide)] at v2
    have v7 := v 7
    rw [exactVal (n:=5) (p:=7) (k:=0) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=425) (p:=7) (k:=0) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=6) (p:=7) (k:=0) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=426) (p:=7) (k:=0) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=7) (p:=7) (k:=1) (by decide) (by decide) (by decide) (by decide),
        exactVal (n:=427) (p:=7) (k:=1) (by decide) (by decide) (by decide) (by decide)] at v7
    omega
  · intro h
    exact (by decide : ¬17∣5) ((h 17 (by decide)).mpr (by decide))

end Stage99
