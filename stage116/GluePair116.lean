import SinglePair116

/-! One exterior prime at arbitrary precision. -/
namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 4096

theorem gluePair116 {p : ℕ} (hp : p=47 ∨ p=139) (n : ℕ) (hn : 0<n)
    (neutral : ∀ {i b : ℕ}, b^i ≡ 1 [MOD 97] → (b=5 ∨ b=2 ∨ b=6710887) →
      24*n ≤ i → ∀ j : ℕ, ∃ k : ℕ, 0<k ∧
        b^k ≡ b^i [MOD (pool114 16777217 1)^n] ∧ b^k ≡ (b^6)^j [MOD 6533]) :
    ∃ z : ℕ, layer114 16777217 1 ((pool114 16777217 1)^n*p) z := by
  let P := pool114 16777217 1
  have hp0 : 0<p := by omega
  have hP : 0<P := by decide
  have hPn : P∣P^n := dvd_pow_self P hn.ne'
  have hpc : P.Coprime p := by rcases hp with rfl|rfl <;> decide
  have hcop := hpc.pow_left n
  have hd : p∣6533 := by rcases hp with rfl|rfl <;> decide
  obtain ⟨x,i,j,k,hi,hj,hk,ei,ej,ek,h5,h2,hr⟩ := mainModel115 n (24*n)
  have ex : ∃ a s t l : ℕ,
      (5^6)^s ≡ poly112 a 16777217 1 0 [MOD p] ∧
      (2^6)^t ≡ poly112 a 16777217 1 1 [MOD p] ∧
      (6710887^6)^l ≡ poly112 a 16777217 1 2 [MOD p] := by
    rcases hp with rfl|rfl
    · exact ⟨0,13,0,0,by decide,by decide,by decide⟩
    exact ⟨47,9,16,10,by decide,by decide,by decide⟩
  obtain ⟨a,s,t,l,es,et,el⟩ := ex
  obtain ⟨z,hx,ha⟩ := Nat.chineseRemainder hcop x a
  have lift (r : ℕ) {m w : ℕ} (h : w ≡ z [MOD m]) :
      poly112 w 16777217 1 r ≡ poly112 z 16777217 1 r [MOD m] := by
    unfold poly112
    split_ifs
    · exact (((h.add_right 1).mul (h.add_right 2)).mul_left _).add_right _
    · exact ((h.mul (h.add_right 2)).mul_left _).add_right _
    exact ((h.mul (h.add_right 1)).mul_left _).add_right _
  have adjust {b e f r : ℕ} (hb : b=5 ∨ b=2 ∨ b=6710887) (hbig : 24*n ≤ e)
      (h0 : b^e ≡ poly112 x 16777217 1 r [MOD P^n])
      (h1 : (b^6)^f ≡ poly112 a 16777217 1 r [MOD p]) :
      ∃ E : ℕ, 0<E ∧ b^E ≡ poly112 z 16777217 1 r [MOD P^n*p] := by
    have h97 : b^e ≡ 1 [MOD 97] := by
      apply (h0.of_dvd ((show 97∣P by decide).trans hPn)).trans
      have aux (w : ℕ) : 16777217*w+1 ≡ 1 [MOD 97] := by
        simpa only [zero_add] using
          (dvd_mul_of_dvd_left (show 97∣16777217 by decide) w).modEq_zero_nat.add_right 1
      unfold poly112
      split_ifs <;> exact aux _
    obtain ⟨E,hE,hE0,hE1⟩ := neutral h97 hb hbig f
    exact ⟨E,hE,(Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨(hE0.trans h0).trans (lift r hx.symm),((hE1.of_dvd hd).trans h1).trans (lift r ha.symm)⟩⟩
  obtain ⟨I,hI,eI⟩ := adjust (Or.inl rfl) hi ei es
  obtain ⟨J,hJ,eJ⟩ := adjust (Or.inr (Or.inl rfl)) hj ej et
  obtain ⟨K,hK,eK⟩ := adjust (Or.inr (Or.inr rfl)) hk ek el
  have hz5 := (hx.symm.dvd_iff ((show 5∣P by decide).trans hPn)).mp h5
  have hz2 := ((hx.add_right 1).symm.dvd_iff ((show 2∣P by decide).trans hPn)).mp h2
  have hzr := ((hx.add_right 2).symm.dvd_iff ((show 6710887∣P by decide).trans hPn)).mp hr
  exact ⟨z,powerPass115 (p:=5) (q:=2) (r:=6710887) (Nat.mul_pos (pow_pos hP n) hp0)
    (dvd_mul_of_dvd_left hPn _) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hz5 (dvd_pow hz2 (by decide)) hzr hI hJ hK eI eJ eK⟩

end Stage116
