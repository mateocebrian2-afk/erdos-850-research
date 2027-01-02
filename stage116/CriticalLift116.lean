import MoveLift116

/-! A saturated generator gives a finite exact threshold. At a new odd
prime, a one-digit test normally suffices. -/
namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2300000

def saturatedLift116 (B M t q : ℕ) :=
  q.Prime ∧ q∣B ∧ q.Coprime (M/(t.gcd M))

def powerLiftIndex116 (M t p q : ℕ) :=
  (q^((p-1)*(M/(t.gcd M)).totient)-1).factorization p

theorem criticalLift116 {B M t p q : ℕ} (hM : 0<M) (hB : B∣M)
    (hp : p.Prime) (hpM : ¬p∣M) (hq : saturatedLift116 B M t q) :
    let b := powerLiftIndex116 M t p q
    (0<b ∧ moveLift116 B M t p b) ∧
    (¬p∣(M/(t.gcd M)).totient → ¬ q^(p-1) ≡ 1 [MOD p^2] → b=1) := by
  intro b
  let c := M/(t.gcd M)
  let a := q^((p-1)*c.totient)
  have hc : 0<c := Nat.div_pos (Nat.le_of_dvd hM (Nat.gcd_dvd_right _ _))
    (Nat.gcd_pos_of_pos_right _ hM)
  obtain ⟨hqp,hqB,hqc⟩ := hq
  have ht := Nat.totient_pos.mpr hc
  have h0 := Nat.sub_pos_of_lt hp.one_lt
  have ha : 1<a := Nat.one_lt_pow (Nat.mul_pos h0 ht).ne' hqp.one_lt
  have h1 : a-1≠0 := by omega
  have he : a ≡ 1 [MOD c] := by
    unfold a
    rw [mul_comm,pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient hqc).pow (p-1)
  have hq' : q.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (fun h => hpM (h.trans (hqB.trans hB)))).symm
  have hf : q^(p-1) ≡ 1 [MOD p] := by
    rw [←Nat.totient_prime hp]
    exact Nat.ModEq.pow_totient hq'
  have hg : a ≡ 1 [MOD p] := by
    unfold a
    rw [pow_mul]
    simpa only [one_pow] using hf.pow c.totient
  have hb : 0<b := hp.factorization_pos_of_dvd h1 ((Nat.modEq_iff_dvd' ha.le).mp hg.symm)
  refine ⟨⟨hb,a,⟨by omega,fun l hl hd => (hl.dvd_of_dvd_pow hd).trans hqB⟩,he,
    Nat.ordProj_dvd (a-1) p,Nat.pow_succ_factorization_not_dvd h1 hp⟩,?_⟩
  intro hpφ hw
  by_contra hb1
  have hh : p^2∣a-1 := (pow_dvd_pow _ (show 2≤b by omega)).trans (Nat.ordProj_dvd (a-1) p)
  have hco : ¬p∣q^(p-1) := fun h => hpM ((hp.dvd_of_dvd_pow h).trans (hqB.trans hB))
  have hk := killReverse114 hp (by decide : 0<2) hco (Or.inr hf) hw (f:=c.totient)
  apply hpφ
  apply hk
  rw [one_pow,←pow_mul]
  exact ((Nat.modEq_iff_dvd' ha.le).mpr hh).symm

end Stage116
