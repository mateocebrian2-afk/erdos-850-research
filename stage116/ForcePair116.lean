import Main115

/-! The three permitted bases have order divisible by six modulo 97.
Taking powers of order six avoids computing their full orders. -/
namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2400000

theorem sixthPair116 {b n : ℕ} (hb : b=2 ∨ b=5 ∨ b=6710887)
    (hn : b^n ≡ 1 [MOD 97]) : 6∣n := by
  have hh : ∃ t c : ℕ, b^t ≡ c [MOD 97] ∧ (c=36 ∨ c=62) := by
    rcases hb with rfl|rfl|rfl
    · exact ⟨8,62,by decide,Or.inr rfl⟩
    · exact ⟨16,36,by decide,Or.inl rfl⟩
    exact ⟨16,62,by decide,Or.inr rfl⟩
  obtain ⟨t,c,hb',hc⟩ := hh
  have h6 : c^6 ≡ 1 [MOD 97] := by rcases hc with rfl|rfl <;> decide
  have hc' : c^n ≡ 1 [MOD 97] := by
    apply (hb'.pow n).symm.trans
    rw [←pow_mul,mul_comm,pow_mul]
    simpa only [one_pow] using hn.pow t
  have hr : c^(n%6) ≡ 1 [MOD 97] := by
    have he := (h6.pow (n/6)).mul_right (c^(n%6))
    rw [←pow_mul,←pow_add,Nat.div_add_mod,one_pow,one_mul] at he
    exact he.symm.trans hc'
  apply Nat.dvd_of_mod_eq_zero
  have hl := Nat.mod_lt n (by decide : 0<6)
  generalize n%6=r at hr hl ⊢
  interval_cases r <;> first | rfl | (rcases hc with rfl|rfl <;> exact absurd hr (by decide))

theorem purePair116 {b n : ℕ} (hn : 0<n)
    (hs : ∀ p : ℕ, p.Prime → p∣n → p=b) : ∃ k : ℕ, n=b^k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n=1
    · exact ⟨0,h⟩
    obtain ⟨p,hp,k,he⟩ := Nat.exists_prime_and_dvd h
    have hk : 0<k := Nat.pos_of_mul_pos_left (show 0<p*k by omega)
    have hlt : k<n := by rw [he];exact (one_mul k).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hp.one_lt hk)
    have hd : k∣n := by rw [he];exact dvd_mul_left _ _
    obtain ⟨l,hl⟩ := ih k hlt hk (fun q hq h => hs q hq (h.trans hd))
    exact ⟨l+1,by rw [pow_succ',←hl,←hs p hp ⟨k,he⟩,he]⟩

theorem forcePair116 {M x : ℕ} (hm : 0<M) (hd : pool114 16777217 1∣M)
    (he : 6533∣M) (hl : layer114 16777217 1 M x) (i : ℕ) (hi : i≤2) :
    ∃ b k : ℕ, (if i=1 then b=2 else b=5 ∨ b=6710887) ∧
      (b^6)^k ≡ poly112 x 16777217 1 i [MOD 6533] := by
  have hb := (baseDvd114 16777217 1 i).trans hd
  have hf := (hl.2.1 i hi).1
  rw [targetOne115] at hf
  obtain ⟨n,hn,hen⟩ := (exactScreen114 hm (fun _ _ h => h.trans hb)).mp hf
  have h97 : n ≡ 1 [MOD 97] := by
    apply (hen.of_dvd ((show 97∣pool114 16777217 1 by unfold pool114; decide).trans hd)).trans
    have aux (w : ℕ) : 16777217*w+1 ≡ 1 [MOD 97] := by
      simpa only [zero_add] using
        (dvd_mul_of_dvd_left (show 97∣16777217 by decide) w).modEq_zero_nat.add_right 1
    unfold poly112
    split_ifs <;> exact aux _
  suffices hh : ∃ b : ℕ, (if i=1 then b=2 else b=5 ∨ b=6710887) ∧
      ∀ p : ℕ, p.Prime → p∣n → p=b by
    obtain ⟨b,hb',hs⟩ := hh
    obtain ⟨k,hk⟩ := purePair116 hn.1 hs
    have hb'' : b=2 ∨ b=5 ∨ b=6710887 := by
      split_ifs at hb'
      · exact Or.inl hb'
      exact Or.inr hb'
    rw [hk] at h97 hen
    obtain ⟨t,ht⟩ := sixthPair116 hb'' h97
    rw [ht,pow_mul] at hen
    exact ⟨b,t,hb',hen.of_dvd he⟩
  by_cases hi1 : i=1
  · refine ⟨2,by simp [hi1],?_⟩
    intro p hp hpn
    have h2 := hn.2 p hp hpn
    rw [base114,if_pos hi1] at h2
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (show p∣2^24 from h2))
  have hE (l : ℕ) (h : l.Prime) (h' : l∣2*16777217+1) : l=5 ∨ l=6710887 := by
    rw [show 2*16777217+1=5*6710887 by decide] at h'
    exact (h.dvd_mul.mp h').imp (Nat.prime_dvd_prime_iff_eq h (by decide : Nat.Prime 5)).mp
      (Nat.prime_dvd_prime_iff_eq h (by norm_num : Nat.Prime 6710887)).mp
  let j := 2-i
  have hj : j≤2 := by unfold j;omega
  have hij : i≠j := by unfold j;omega
  have hj1 : j≠1 := by unfold j;omega
  obtain ⟨hh,hg,_⟩ := hl.2.1 j hj
  obtain ⟨l,hlp,hlg⟩ := Nat.exists_prime_and_dvd hg.ne'
  have hle : l∣2*16777217+1 := by simpa only [base114,hj1,↓reduceIte] using hh.1.2 l hlp hlg
  have hco := hl.2.2 i j hi hj hij
  rw [targetOne115,←hen.gcd_eq] at hco
  have hlN : ¬ l∣n := by
    intro ht
    have hc := Nat.dvd_gcd (Nat.dvd_gcd ht (hlg.trans (Nat.gcd_dvd_right _ _))) hlg
    rw [hco.gcd_eq_one] at hc
    exact hlp.not_dvd_one hc
  have hs' (z : ℕ) (hz : z.Prime) (hz' : z∣n) : z=5 ∨ z=6710887 :=
    hE z hz (by simpa only [base114,hi1,↓reduceIte] using hn.2 z hz hz')
  rcases hE l hlp hle with heq|heq
  · refine ⟨6710887,by simp [hi1],fun z hz h => ?_⟩
    exact (hs' z hz h).resolve_left (fun h' => hlN ((h'.trans heq.symm) ▸ h))
  refine ⟨5,by simp [hi1],fun z hz h => ?_⟩
  exact (hs' z hz h).resolve_right (fun h' => hlN ((h'.trans heq.symm) ▸ h))

end Stage116
