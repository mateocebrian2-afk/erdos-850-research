import StepAnchor117

namespace Stage117
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116
set_option maxHeartbeats 2400000

theorem henselAnchor117 {u v z i p b L : ℕ} (hu : 0<u) (hv : 0<v) (hne : u≠v)
    (hu4 : u≠4*v) (hi : i≤2) (hp : p.Prime) (hb : v+4*u*(u+v)<2^b)
    (hL : ¬p∣L) (ht : p^(3*b)∣target114 z u v i) (k : ℕ) :
    ∃ w : ℕ, z ≡ w [MOD v*(L*p^b)] ∧ p^k∣target114 w u v i := by
  have aux (n : ℕ) : ∃ w : ℕ, z ≡ w [MOD v*(L*p^b)] ∧ p^(3*b+n)∣poly112 w u v i := by
    induction n with
    | zero => exact ⟨z,Nat.ModEq.rfl,polyAnchor117 ht⟩
    | succ n ih =>
      obtain ⟨w,hw,h⟩ := ih
      obtain ⟨y,hy,hy'⟩ := stepAnchor117 hu hv hne hu4 hi hp hb hL (Nat.le_add_right _ _) h
      exact ⟨y,hw.trans hy,hy'⟩
  obtain ⟨w,hw,hh⟩ := aux k
  refine ⟨w,hw,?_⟩
  let c := (poly112 w u v i).gcd v
  have hc : 0<c := Nat.gcd_pos_of_pos_right _ hv
  have he : c*target114 w u v i=poly112 w u v i := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hz : 0<poly112 w u v i := by unfold poly112;split_ifs <;> positivity
  have hpos : 0<target114 w u v i := Nat.pos_of_mul_pos_left (show 0<c*target114 w u v i by rwa [he])
  have hc' := smallAnchor117 (b:=b) hc hp (lt_of_le_of_lt (Nat.gcd_le_right _ hv) (by omega))
  rw [←he,hp.pow_dvd_iff_le_factorization (Nat.mul_pos hc hpos).ne',
    Nat.factorization_mul hc.ne' hpos.ne',Finsupp.add_apply] at hh
  rw [hp.pow_dvd_iff_le_factorization hpos.ne']
  omega

end Stage117
