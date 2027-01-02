import Main114

/-! A simultaneous triple of product representatives suffices for the
entire layer, including the zero patterns, at an integral step. -/
namespace Stage115
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

theorem targetOne115 (x u i : ℕ) : target114 x u 1 i=poly112 x u 1 i := by
  simp [target114]

theorem pass115 {x u M : ℕ} (hM : 0<M) (hd : pool114 u 1∣M)
    (r : ℕ → ℕ) (hr : ∀ i : ℕ, i≤2 →
      1<r i ∧ supported114 (base114 u 1 i) (r i) ∧
      r i ≡ poly112 x u 1 i [MOD M] ∧ (∀ p : ℕ, p.Prime → p∣r i → p∣x+i))
    (hpair : ∀ i j : ℕ, i≤2 → j≤2 → i≠j → (r i).Coprime (r j)) :
    layer114 u 1 M x := by
  have ht (i : ℕ) (hi : i≤2) : r i ≡ target114 x u 1 i [MOD M] := by
    rw [targetOne115]
    exact (hr i hi).2.2.1
  refine ⟨one_dvd _,?_,?_⟩
  · intro i hi
    obtain ⟨h1,hs,he,hx⟩ := hr i hi
    have hb := (baseDvd114 u 1 i).trans hd
    refine ⟨(exactScreen114 hM (fun _ _ hp => hp.trans hb)).mpr ⟨_,hs,ht i hi⟩,?_,?_⟩
    · obtain ⟨p,hp,hpr⟩ := Nat.exists_prime_and_dvd h1.ne'
      rw [←(ht i hi).gcd_eq]
      exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hM)
        (Nat.dvd_gcd hpr ((hs.2 p hp hpr).trans hb)))
    intro p hp hpm
    have hi' : x+u*block95 x/1+i=(x+i)*poly112 x u 1 i := by
      interval_cases i <;> norm_num [block95,poly112] <;> ring
    rw [hi',hp.dvd_mul]
    exact ⟨Or.inl,fun h => h.elim id fun h' => hx p hp ((he.dvd_iff hpm).mpr h')⟩
  intro i j hi hj hne
  rw [←(ht i hi).gcd_eq,←(ht j hj).gcd_eq]
  exact ((hpair i j hi hj hne).of_dvd_left (Nat.gcd_dvd_left _ _)).of_dvd_right
    (Nat.gcd_dvd_left _ _)

theorem powerPass115 {u M x p q r i j k : ℕ} (hM : 0<M) (hd : pool114 u 1∣M)
    (hu : 1≤u) (hp : 1<p) (hq : 1<q) (hr : 1<r)
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r)
    (hpe : p∣2*u+1) (hqd : q∣u-1) (hre : r∣2*u+1)
    (hp0 : p∣x) (hq1 : q∣(x+1)^2) (hr2 : r∣x+2)
    (hi : 0 < i) (hj : 0<j) (hk : 0<k)
    (h0 : p^i ≡ poly112 x u 1 0 [MOD M])
    (h1 : q^j ≡ poly112 x u 1 1 [MOD M])
    (h2 : r^k ≡ poly112 x u 1 2 [MOD M]) :
    layer114 u 1 M x := by
  let f := fun t : ℕ => if t=0 then p^i else if t=1 then q^j else r^k
  have aux {a b w l t : ℕ} (ha : 1<a) (hb : 0<b) (hw : a∣w) (hl : a∣l^2) (ht : a^b ≡ t [MOD M]) :
      1<a^b ∧ supported114 w (a^b) ∧ a^b ≡ t [MOD M] ∧
        ∀ s : ℕ, s.Prime → s∣a^b → s∣l :=
    ⟨Nat.one_lt_pow hb.ne' ha,⟨pow_pos (by omega) _,fun _ hs h => (hs.dvd_of_dvd_pow h).trans hw⟩,
      ht,fun _ hs h => hs.dvd_of_dvd_pow ((hs.dvd_of_dvd_pow h).trans hl)⟩
  apply pass115 hM hd f
  · intro t h
    interval_cases t
    · exact aux hp hi hpe (dvd_pow hp0 (by decide)) h0
    · exact aux hq hj (show q∣u-1+(1-u) by simpa [Nat.sub_eq_zero_of_le hu] using hqd) hq1 h1
    exact aux hr hk hre (dvd_pow hr2 (by decide)) h2
  intro a b ha hb hn
  have h01 := (hpq.pow_left i).pow_right j
  have h02 := (hpr.pow_left i).pow_right k
  have h12 := (hqr.pow_left j).pow_right k
  interval_cases a <;> interval_cases b <;>
    first | exact h01 | exact h02 | exact h12 | exact h01.symm | exact h02.symm |
      exact h12.symm | exact (hn rfl).elim

end Stage115
