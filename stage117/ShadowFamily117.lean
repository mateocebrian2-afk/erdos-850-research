import ModelFamily117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096


/-- Weakened support test on the three unreduced values, permitting
an independent choice of generator at either endpoint. -/
def shadowFamily117 (u v m x : ℕ) :=
  ∀ i : ℕ, i≤2 → ∃ n b : ℕ, (if i=1 then b=2 else b=5 ∨ b=6710887) ∧
    0<n ∧ (∀ p : ℕ, p.Prime → p∣n → inFamily117 b p) ∧ n ≡ poly112 x u v i [MOD m]

theorem rejectFamily117 {u v x : ℕ} (hu : u ≡ 16777217 [MOD modulusFamily117])
    (hv : v ≡ 1 [MOD modulusFamily117]) : ¬shadowFamily117 u v modulusFamily117 x := by
  intro hl
  obtain ⟨n,q,hq,hn,hs,h⟩ := hl 1 (by decide)
  change q=2 at hq
  subst q
  obtain ⟨j,hj⟩ := reduceFamily117 (Or.inl rfl) hn hs (h.trans (polyFamily117 hu hv x 1))
  have hc := (cyclePair116 (by decide : 2=5 ∨ 2=2 ∨ 2=6710887) j).trans hj
  have H (i : ℕ) (hi : i=0 ∨ i=2) :
      poly112 x 16777217 1 i ≡ 1 [MOD 6533] ∧ poly112 x 16777217 1 1 ≡ 1 [MOD 6533] := by
    obtain ⟨m,b,hb,hm,ht,he⟩ := hl i (by omega)
    rw [if_neg (by omega : i≠1)] at hb
    obtain ⟨k,hk⟩ := reduceFamily117 (Or.inr hb) hm ht (he.trans (polyFamily117 hu hv x i))
    have ha := (cyclePair116 (by omega : b=5 ∨ b=2 ∨ b=6710887) k).trans hk
    have hf := testPair116 hb ⟨_,Nat.mod_lt k (by decide)⟩ ⟨_,Nat.mod_lt j (by decide)⟩
      (edgePair116 hi ha hc)
    change k%23=0 ∧ j%23=0 at hf
    exact ⟨by simpa only [hf.1,pow_zero] using ha.symm,
      by simpa only [hf.2,pow_zero] using hc.symm⟩
  apply (by decide : ¬6533∣2*16777217)
  apply second115 (x:=x) (v:=1)
  intro i hi
  by_cases h : i=1
  · subst i;exact (H 0 (Or.inl rfl)).2
  exact (H i (by omega)).1

theorem layerFamily117 {u v M x : ℕ} (hv : 0<v) (hM : 0<M) (hd : pool114 u v∣M)
    (hm : 6533∣M) (hc : coverFamily117 u v) : ¬layer114 u v M x := by
  intro hl
  obtain ⟨hu,hv',hD,hE⟩ := hc
  have h97 : 97∣u :=
    (hu.dvd_iff (by decide : 97∣modulusFamily117)).mpr (by decide)
  have huM : u∣M := (show u∣pool114 u v by
    unfold pool114;exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _).trans hd
  have hmul := (by decide : Nat.Coprime 97 6533).mul_dvd_of_dvd_of_dvd (h97.trans huM) hm
  obtain ⟨n,hn⟩ := values116 hM hd hl
  apply rejectFamily117 (x:=x) hu hv'
  intro i hi
  obtain ⟨hn',he⟩ := hn i hi
  have hpos : 0<value116 x u v i (n i) :=
    Nat.mul_pos (Nat.gcd_pos_of_pos_right _ hv) hn'.1
  have ht := (valueEq116 he).of_dvd hmul
  have split (p : ℕ) (hp : p.Prime) (hp' : p∣value116 x u v i (n i)) : p∣v ∨ p∣n i :=
    (hp.dvd_mul.mp hp').imp_left fun h => h.trans (Nat.gcd_dvd_right _ _)
  by_cases hi1 : i=1
  · refine ⟨_,2,by rw [if_pos hi1],hpos,?_,ht⟩
    intro p hp h
    apply hD p hp
    exact (split p hp h).imp_right fun hh => by
      simpa only [base114,hi1,↓reduceIte] using hn'.2 p hp hh
  let j := 2-i
  have hj : j≤2 := by unfold j;omega
  have hij : i≠j := by unfold j;omega
  have hj1 : j≠1 := by unfold j;omega
  obtain ⟨hh,hg,_⟩ := hl.2.1 j hj
  obtain ⟨l,hlp,hlg⟩ := Nat.exists_prime_and_dvd hg.ne'
  have hle : l∣2*u+v := by simpa only [base114,hj1,↓reduceIte] using hh.1.2 l hlp hlg
  have hco := hl.2.2 i j hi hj hij
  rw [←he.gcd_eq] at hco
  obtain ⟨b,hb,hb'⟩ := hE l hlp hle
  refine ⟨_,b,by rw [if_neg hi1];exact hb,hpos,?_,ht⟩
  intro p hp h
  apply hb' p hp
  apply (split p hp h).imp_right
  intro hpn
  refine ⟨by simpa only [base114,hi1,↓reduceIte] using hn'.2 p hp hpn,?_⟩
  rintro rfl
  have hh' := Nat.dvd_gcd (Nat.dvd_gcd hpn (hlg.trans (Nat.gcd_dvd_right _ _))) hlg
  rw [hco.gcd_eq_one] at hh'
  exact hp.not_dvd_one hh'

theorem excludeFamily117 {u v : ℕ} (hu : 0<u) (hv : 0<v) (hc : u.Coprime v)
    (h : coverFamily117 u v) : ¬match113 u v := by
  intro hm
  obtain ⟨hne,hl⟩ := allDepth114 hu hv hc hm
  have hp := (poolSize114 hu hv hne).1
  have hs : 0<6533*pool114 u v := Nat.mul_pos (by decide) (by omega)
  obtain ⟨x,_,hx⟩ := hl _ hs (dvd_mul_left _ _)
  exact layerFamily117 hv hs (dvd_mul_left _ _) (dvd_mul_right _ _) h hx

end Stage117
