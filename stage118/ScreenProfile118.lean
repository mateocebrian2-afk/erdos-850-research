import SeedProfile118
import RebuildProfile118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Filter
set_option maxHeartbeats 2400000

theorem screenProfile118 {u v M z w : ℕ} {f : triple116 u v}
    {S : Fin 3 → Finset ℕ} {c d : Fin 3 → ℕ}
    {E : ℕ → Fin 3 → ℕ → ℕ}
    (hu : 0<u) (hv : 0<v) (hm : 0<M) (hd : pool114 u v∣M)
    (h : seedProfile118 f S c d E z)
    (hw : w ≡ z [MOD v*pool114 u v])
    (ha : ∀ i : Fin 3, valueProfile118 S c d E (4*u*(v*M)) i ≡ poly112 w u v i.val [MOD v*M])
    (i : Fin 3) :
    screen114 (base114 u v i.val) M (target114 w u v i.val) ∧
      ∀ e : ℕ, (f i).val^e∣M → (f i).val^e∣target114 w u v i.val := by
  let N := 4*u*(v*M)
  have hn : 0<N := Nat.mul_pos (Nat.mul_pos (by decide) hu) (Nat.mul_pos hv hm)
  have hmn : M∣N := (dvd_mul_left M v).trans (dvd_mul_left _ _)
  obtain ⟨hf,_,_,_,_,hc,_⟩ := h
  obtain ⟨hc0,hcv,hs,hq,hb⟩ := hf i
  have hc' : (poly112 w u v i.val).gcd v=c i :=
    (polyProfile118 (u:=u) (v:=v) (i:=i.val)
      (hw.of_dvd (dvd_mul_right _ _))).gcd_eq.trans (hc i)
  let t := evalProfile118 (S i) N (E N.totient i)
  have ht : d i*t ≡ target114 w u v i.val [MOD M] := by
    apply Nat.ModEq.mul_left_cancel' hc0.ne'
    rw [←mul_assoc]
    have he : c i*target114 w u v i.val=poly112 w u v i.val := by
      unfold target114
      rw [←hc',Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    rw [he]
    exact (ha i).of_dvd (Nat.mul_dvd_mul hcv (dvd_refl _))
  refine ⟨(exactScreen114 hm (fun _ _ hp => hp.trans
    ((baseDvd114 _ _ i.val).trans hd))).mpr ⟨_,supportedProfile118 hs hb _,ht⟩,?_⟩
  intro e he
  apply (ht.dvd_iff he).mp
  exact dvd_mul_of_dvd_right (divisibleProfile118 hn (hb _ hq).1 hq (he.trans hmn) _) _

theorem sufficientProfile118 {u v M z : ℕ} {f : triple116 u v}
    {S : Fin 3 → Finset ℕ} {c d : Fin 3 → ℕ}
    {E : ℕ → Fin 3 → ℕ → ℕ}
    (hu : 0<u) (hv : 0<v) (hP : 0<pool114 u v)
    (hm : 0<M) (hd : pool114 u v∣M)
    (h : seedProfile118 f S c d E z)
    (he : curveProfile118 u v (4*u*(v*M)) (valueProfile118 S c d E (4*u*(v*M)))) :
    rooted116 u v f M := by
  obtain ⟨w,hw,ha⟩ := realizeProfile118 hu hv hP hm hd h he
  have hs := screenProfile118 hu hv hm hd h hw ha
  have hl := direct116 hP (dvd_refl _) hv hw.symm h.2.2.2.2.1
  exact ⟨w,rebuildProfile118 hm hd hl (fun i => (hs i).1),fun i => (hs i).2⟩

end Stage118
