import Main115

/-! Reflection around the middle row commutes with the layer, including
the division by v in the upper value and the normalization of all targets. -/
namespace Stage116
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115
set_option maxHeartbeats 2400000

theorem targetReflect116 {u v M w z i : ℕ} (hv : 0<v)
    (hz : z+w+2 ≡ 0 [MOD v*M]) (hi : i≤2) :
    target114 z u v (2-i) ≡ target114 w u v i [MOD M] := by
  have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hz
  push_cast at hh
  have hw : (w : ZMod (v*M)) = -(z : ZMod (v*M))-2 := by
    linear_combination hh
  have hp : poly112 z u v (2-i) ≡ poly112 w u v i [MOD v*M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    interval_cases i <;> norm_num [poly112,hw] <;> ring
  have he := (hp.of_dvd (dvd_mul_right v M)).gcd_eq
  let c := (poly112 w u v i).gcd v
  have hc : 0<c := Nat.gcd_pos_of_pos_right _ hv
  have hd : c∣poly112 z u v (2-i) := by unfold c;rw [←he];exact Nat.gcd_dvd_left _ _
  have hv' : c∣v := Nat.gcd_dvd_right _ _
  unfold target114
  rw [he]
  apply Nat.ModEq.mul_left_cancel' hc.ne'
  rw [Nat.mul_div_cancel' hd,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  exact hp.of_dvd (Nat.mul_dvd_mul hv' (dvd_refl M))

theorem blockReflect116 {M w z : ℕ} (hz : z+w+2 ≡ 0 [MOD M]) :
    block95 z + block95 w ≡ 0 [MOD M] := by
  have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hz
  push_cast at hh
  have hw : (w : ZMod M) = -(z : ZMod M)-2 := by linear_combination hh
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  unfold block95
  push_cast
  rw [hw]
  ring

theorem dvdReflect116 {p y x i : ℕ} (hi : i≤2) (h : x+y+2 ≡ 0 [MOD p]) :
    p∣y+i ↔ p∣x+(2-i) := by
  have hh := Nat.modEq_zero_iff_dvd.mp h
  rw [show x+y+2=x+(2-i)+(y+i) by omega] at hh
  exact ⟨fun hy => (Nat.dvd_add_left hy).mp hh,fun hx => (Nat.dvd_add_right hx).mp hh⟩

theorem reflect116 {u v M w z : ℕ} (hv : 0<v) (hM : 0<M) (hd : pool114 u v∣M)
    (hz : z+w+2 ≡ 0 [MOD v*M]) (hl : layer114 u v M z) : layer114 u v M w := by
  have hP := blockReflect116 hz
  have hw := (Nat.dvd_add_right hl.1).mp
    (Nat.modEq_zero_iff_dvd.mp (hP.of_dvd (dvd_mul_right _ _)))
  have he : u*block95 z/v + u*block95 w/v ≡ 0 [MOD M] := by
    apply Nat.ModEq.mul_left_cancel' hv.ne'
    rw [mul_add,Nat.mul_div_cancel' (dvd_mul_of_dvd_right hl.1 _),
      Nat.mul_div_cancel' (dvd_mul_of_dvd_right hw _),←mul_add,mul_zero]
    simpa only [mul_zero] using hP.mul_left u
  have hx := hz.of_dvd (dvd_mul_left M v)
  have hy : z+u*block95 z/v + (w+u*block95 w/v)+2 ≡ 0 [MOD M] := by
    have hh := hx.add he
    rw [add_zero] at hh
    exact (show z+u*block95 z/v + (w+u*block95 w/v)+2 =
      z+w+2 + (u*block95 z/v + u*block95 w/v) by omega) ▸ hh
  have ht := fun i hi => targetReflect116 (u:=u) (i:=i) hv hz hi
  refine ⟨hw,?_,?_⟩
  · intro i hi
    obtain ⟨hc,hg,hb⟩ := hl.2.1 (2-i) (by omega)
    rw [show base114 u v (2-i)=base114 u v i by
      unfold base114;split_ifs <;> first | rfl | omega] at hc
    have hh (t : ℕ) := exactScreen114 (t:=t) hM (fun _ _ h => h.trans ((baseDvd114 u v i).trans hd))
    obtain ⟨n,hs,hn⟩ := (hh _).mp hc
    refine ⟨(hh _).mpr ⟨n,hs,hn.trans (ht i hi)⟩,by rwa [←(ht i hi).gcd_eq],?_⟩
    intro q hq hqM
    exact (dvdReflect116 hi (hx.of_dvd hqM)).trans
      ((hb q hq hqM).trans (dvdReflect116 hi (hy.of_dvd hqM)).symm)
  intro i j hi hj hij
  rw [←(ht i hi).gcd_eq,←(ht j hj).gcd_eq]
  exact hl.2.2 (2-i) (2-j) (by omega) (by omega) (by omega)

end Stage116
