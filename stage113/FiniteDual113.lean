import MainDual113

/-! A test on the slope alone, at one digit beyond the full
quadratic error, including the prime 3. -/
namespace Stage113
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112
set_option maxHeartbeats 2300000

theorem finiteDual113 {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) (hsize : 2*v≤35*u) :
    ∃ d L q a b t : ℕ, 0<d ∧ 0<L ∧ v=d*L ∧ d.Coprime L ∧ q.Prime ∧ ¬q∣d ∧ 0<a ∧
      q^a∣2*u+v ∧ (q^(a+1)∣2*u+v ↔ q=3) ∧ b=L.factorization q+2*a ∧
      0<t ∧ t∣(u-v+(v-u))^(q^(b+1)*baseDual113 u d L).totient ∧
      t ≡ d [MOD u*radAlt112 L] ∧ L*t+u ≡ v [MOD (d*radAlt112 d)^2] ∧
      t ≡ d [MOD u*q^a] ∧ ¬ t ≡ d [MOD q^(a+1)] ∧
      q^(b+1)∣L*t^2+u*(t+d) ∧
      (q:ℤ)^b ∣ testDual113 u v d t 1 ∧
      ¬(q:ℤ)^(b+1) ∣ testDual113 u v d t 1 ∧
      (q:ℤ)^(b+1) ∣ testDual113 u v d t 2 := by
  obtain ⟨g,d,n,H,L,Q,_,hd,hdn,hH,hl,hQ,ex,_,en,ev,hcl,eX,_,eF,ho,_,hdeep,hrep⟩ :=
    mainDual113 hx hxy hs hu hv hc he
  obtain ⟨q,hq,hb⟩ := hdeep (Or.inl hsize)
  let a := H.factorization q
  let b := L.factorization q+2*a
  have hm : q^(b+1)∣Q := (hq.pow_dvd_iff_le_factorization (by omega : Q≠0)).mpr hb
  obtain ⟨hqH,hqE⟩ := ho q hq ((dvd_pow_self _ (Nat.succ_ne_zero b)).trans hm)
  have hqd : ¬q∣d := by
    intro ht
    have hh : q∣x+1 := by rw [ex];exact dvd_mul_of_dvd_left ht _
    have hh' : q∣x*(x+2) := by rw [eX];exact dvd_mul_of_dvd_right hqH _
    apply hq.not_dvd_one
    rcases hq.dvd_mul.mp hh' with h|h
    · simpa using Nat.dvd_sub hh h
    simpa using Nat.dvd_sub h hh
  have ha : 0<a := hq.factorization_pos_of_dvd hH.ne' hqH
  have hqa : q^a∣H := Nat.ordProj_dvd _ _
  have hab : a≤b := by unfold b;omega
  obtain ⟨_,hE,hE3⟩ := liftAlt112 hu hc ev en eF hq ha hqd hqE hqa
    (Nat.pow_succ_factorization_not_dvd hH.ne' hq)
    ((pow_dvd_pow q (show a+1≤b+1 by omega)).trans hm)
  obtain ⟨t,ht,htD,htn,ht1,ht2,htF,htest⟩ := hrep _ hm
  have htn' := htn.of_dvd (pow_dvd_pow q (show a≤b+1 by omega))
  have hlh : (L*H^2).factorization q=b := by
    rw [Nat.factorization_mul hl.ne' (by positivity),Finsupp.add_apply,Nat.factorization_pow,
      Finsupp.smul_apply,smul_eq_mul]
  have h1 : q^b ∣ L^1*H^(1+1) := by
    rw [pow_one]
    exact (hq.pow_dvd_iff_le_factorization (by positivity : L*H^2≠0)).mpr hlh.ge
  have h2 : ¬q^(b+1) ∣ L^1*H^(1+1) := by
    rw [pow_one]
    intro h
    have ht := (hq.pow_dvd_iff_le_factorization (by positivity : L*H^2≠0)).mp h
    omega
  have h3 : q^(b+1) ∣ L^2*H^(2+1) := by
    have h := Nat.mul_dvd_mul h1 (dvd_mul_of_dvd_right hqH L)
    rw [pow_succ]
    convert h using 1
    ring
  have hqu : ¬q∣u := by
    intro ht'
    have hqv := (Nat.dvd_add_right (dvd_mul_of_dvd_right ht' 2)).mp hqE
    exact hq.not_dvd_one (by simpa only [hc.gcd_eq_one] using Nat.dvd_gcd ht' hqv)
  have hcq := (hq.coprime_iff_not_dvd.mpr hqu).symm.pow_right a
  refine ⟨d,L,q,a,b,t,hd,hl,ev,hcl,hq,hqd,ha,hE,hE3,rfl,ht,htD,ht1,ht2,?_,?_,htF,?_,?_,?_⟩
  · apply (Nat.modEq_and_modEq_iff_modEq_mul hcq).mp
    refine ⟨ht1.of_dvd (dvd_mul_right _ _),htn'.trans ?_⟩
    rw [en]
    simpa only [add_zero] using (dvd_mul_of_dvd_right hqa u).modEq_zero_nat.add_left d
  · intro h
    have hn := (htn.of_dvd (pow_dvd_pow q (show a+1≤b+1 by omega))).symm.trans h
    have hh := (Nat.modEq_iff_dvd' hdn.le).mp hn.symm
    rw [en,Nat.add_sub_cancel_left] at hh
    exact (Nat.pow_succ_factorization_not_dvd hH.ne' hq)
      (((hq.coprime_iff_not_dvd.mpr hqu).pow_left _).dvd_of_dvd_mul_left hh)
  · simpa only [Nat.cast_pow] using (htest _ (pow_dvd_pow q (Nat.le_succ b)) 1).1.mpr h1
  · simpa only [Nat.cast_pow] using mt (htest _ (dvd_refl _) 1).1.mp h2
  · simpa only [Nat.cast_pow] using (htest _ (dvd_refl _) 2).1.mpr h3

end Stage113
