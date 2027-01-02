import Finite117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

def regular117 {u v : ℕ} (f : triple116 u v) (A p : ℕ) :=
  (¬p∣A.totient) ∧ ∀ i : Fin 3, ¬ (f i).val^(p-1) ≡ 1 [MOD p^2]

theorem cancelFull117 {M q t : ℕ} (hm : 0<M) (hq : q.Prime)
    (ht : ∀ a : ℕ, q^a∣M → q^a∣t) : q.Coprime (M/(t.gcd M)) := by
  apply hq.coprime_iff_not_dvd.mpr
  intro h
  have he := Nat.ordProj_dvd M q
  apply Nat.pow_succ_factorization_not_dvd hm.ne' hq
  rw [pow_succ]
  have hh := Nat.mul_dvd_mul (Nat.dvd_gcd (ht _ he) he) h
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)] at hh

theorem regularLift117 {u v A p h : ℕ} {f : triple116 u v}
    (hA : 0<A) (hd : pool114 u v∣A) (hp : p.Prime) (hpA : ¬p∣A)
    (hh : 0<h) (hf : anchors116 u v f) (hr : regular117 f A p)
    (hw : rooted116 u v f (A^h*p)) (k : ℕ) : rooted116 u v f (A^h*p^k) := by
  obtain ⟨z,hl,hz⟩ := hw
  have hm := pow_pos hA h
  have hd' := hd.trans (dvd_pow_self _ hh.ne')
  have hpM : ¬p∣A^h := fun d => hpA (hp.dvd_of_dvd_pow d)
  have ho : Odd p := hp.odd_of_ne_two (by
    rintro rfl;exact hpA ((evenPool116 u v).trans hd))
  have hg (i : Fin 3) (a : ℕ) (ha : (f i).val^a ∣ A^h) :
      (f i).val^a ∣ target114 z u v i.val := hz i a (dvd_mul_of_dvd_left ha _)
  refine ⟨z,singleLift116 hm hd' hp hpM ho ?_ hl k,?_⟩
  · intro j hj
    let i : Fin 3 := ⟨j,by omega⟩
    obtain ⟨hq,hqb⟩ := hf.2 i
    refine ⟨(f i).val,⟨hq,hqb,cancelFull117 hm hq (hg i)⟩,?_,hr.2 i⟩
    intro ht
    have hu := ht.trans (Nat.totient_dvd_of_dvd
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right (target114 z u v j) (A^h))))
    exact (hp.dvd_mul.mp (hu.trans (totientBoundLift116 hA h))).elim hr.1 hpM
  intro i e he
  have hq := (hf.2 i).2.trans ((baseDvd114 _ _ _).trans hd)
  have hco := hp.coprime_iff_not_dvd.mpr (fun h => hpA (h.trans hq))
  exact hg i e (((hco.symm.pow_left e).pow_right k).dvd_of_dvd_mul_right he)

end Stage117
