import RejectLock117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

theorem layerLock117 {u v M x : ℕ} (hv : 0<v) (hM : 0<M) (hd : pool114 u v∣M)
    (hm : 6533∣M) (hc : coverLock117 u v) : ¬layer114 u v M x := by
  intro hl
  obtain ⟨hu,hv',hD,hE⟩ := hc
  have huM : u∣M := (show u∣pool114 u v by
    unfold pool114;exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _).trans hd
  obtain ⟨n,hn⟩ := values116 hM hd hl
  have poly (i : ℕ) : poly112 x u v i ≡ poly112 x 16777217 1 i [MOD 6533] := by
    unfold poly112
    split_ifs <;> exact (hu.mul_right _).add hv'
  have data (i : ℕ) (hi : i≤2) : 0<value116 x u v i (n i) ∧
      value116 x u v i (n i) ≡ poly112 x 16777217 1 i [MOD 6533] ∧
      ∀ p : ℕ, p.Prime → p∣value116 x u v i (n i) → p∣v ∨ p∣n i := by
    obtain ⟨hn',he⟩ := hn i hi
    refine ⟨Nat.mul_pos (Nat.gcd_pos_of_pos_right _ hv) hn'.1,
      ((valueEq116 he).of_dvd hm).trans (poly i),?_⟩
    exact fun p hp h => (hp.dvd_mul.mp h).imp_left fun d => d.trans (Nat.gcd_dvd_right _ _)
  apply rejectLock117 (x:=x)
  · obtain ⟨hpos,ht,split⟩ := data 1 (by decide)
    obtain ⟨j,hj⟩ := centerLock117 hpos (fun p hp h => hD p hp
      ((split p hp h).imp_right fun hh => by
        simpa [base114] using (hn 1 (by decide)).1.2 p hp hh))
    exact ⟨j,hj.symm.trans ht⟩
  intro i hi'
  have hi : i≤2 := by omega
  have hi1 : i≠1 := by omega
  obtain ⟨hpos,ht,split⟩ := data i hi
  obtain ⟨hn',he⟩ := hn i hi
  let j := 2-i
  have hj : j≤2 := by unfold j;omega
  have hij : i≠j := by unfold j;omega
  have hj1 : j≠1 := by unfold j;omega
  obtain ⟨hh,hg,_⟩ := hl.2.1 j hj
  obtain ⟨l,hlp,hlg⟩ := Nat.exists_prime_and_dvd hg.ne'
  have hle : l∣2*u+v := by simpa only [base114,hj1,↓reduceIte] using hh.1.2 l hlp hlg
  have hco := hl.2.2 i j hi hj hij
  rw [←he.gcd_eq] at hco
  obtain ⟨s,g,hs,hv1,hord,hpair⟩ := hE l hlp hle
  have hsup : ∀ p : ℕ, p.Prime → p∣value116 x u v i (n i) → pairLock117 s g p := by
    intro p hp h
    apply hpair p hp
    apply (split p hp h).imp_right
    intro hpn
    refine ⟨by simpa only [base114,hi1,↓reduceIte] using hn'.2 p hp hpn,?_⟩
    rintro rfl
    have hh' := Nat.dvd_gcd (Nat.dvd_gcd hpn (hlg.trans (Nat.gcd_dvd_right _ _))) hlg
    rw [hco.gcd_eq_one] at hh'
    exact hp.not_dvd_one hh'
  obtain ⟨k,hk,hg'⟩ := supportLock117 hpos hsup
  have hh : poly112 x u v i ≡ 1 [MOD s] := by
    have H (w : ℕ) : u*w+v ≡ 1 [MOD s] := by
      simpa only [zero_add] using (dvd_mul_of_dvd_left hs w).modEq_zero_nat.add hv1
    unfold poly112
    split_ifs <;> exact H _
  obtain ⟨t,het⟩ := hord k (hg'.symm.trans (((valueEq116 he).of_dvd (hs.trans huM)).trans hh))
  rw [het,pow_mul] at hk
  exact ⟨t,hk.symm.trans ht⟩

theorem excludeLock117 {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v)
    (h : coverLock117 u v) : ¬match113 u v := by
  intro hm
  obtain ⟨hne,hl⟩ := allDepth114 hu hv hc hm
  have hp := (poolSize114 hu hv hne).1
  have hs : 0<6533*pool114 u v := Nat.mul_pos (by decide) (by omega)
  obtain ⟨x,_,hx⟩ := hl _ hs (dvd_mul_left _ _)
  exact layerLock117 hv hs (dvd_mul_left _ _) (dvd_mul_right _ _) h hx

end Stage117
