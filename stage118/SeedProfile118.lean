import LinearProfile118
import CurveProfile118
import ValueProfile118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Filter
set_option maxHeartbeats 2400000

def seedProfile118 {u v : ℕ} (f : triple116 u v) (S : Fin 3 → Finset ℕ)
    (c d : Fin 3 → ℕ) (E : ℕ → Fin 3 → ℕ → ℕ) (z : ℕ) :=
  let P := pool114 u v
  let L := 2*u*(v*P)
  (∀ i : Fin 3, frameProfile118 u v i.val (f i).val (S i) (c i) (d i)) ∧
  apartProfile118 S d ∧
  (∀ i : Fin 3, ∀ p : ℕ, compatibleProfile118 (fun m => E m i p)) ∧
  z < L ∧ layer114 u v P z ∧
  (∀ i : Fin 3, (poly112 z u v i.val).gcd v=c i) ∧
  (∀ i : Fin 3, valueProfile118 S c d E L i ≡ poly112 z u v i.val [MOD L])

/-- The seed has finite precision 2uvP, so division by 2u fixes the
lower residue modulo vP. -/
theorem seedSelectProfile118 {u v : ℕ} {f : triple116 u v}
    {S : Fin 3 → Finset ℕ} {c d : Fin 3 → ℕ}
    {X : ℕ → ℕ} {E : ℕ → Fin 3 → ℕ → ℕ}
    (hu : 0<u) (hv : 0<v) (hP : 0<pool114 u v)
    (h : jointProfile118 f S c d)
    (he : periodicData118 (u:=u) (v:=v) S c d X E) :
    ∃ z : ℕ, seedProfile118 f S c d E z := by
  let P := pool114 u v
  let L := 2*u*(v*P)
  have hp := Nat.mul_pos hv hP
  have hl : 0<L := Nat.mul_pos (Nat.mul_pos (by decide) hu) hp
  obtain ⟨hlay,hc⟩ := startProfile118 hv he P hP (dvd_refl _)
  have hx : X L ≡ X (v*P) [MOD v*P] := he.1.2 _ _ hp hl (dvd_mul_left _ _)
  refine ⟨X L,h.1,apartSelectProfile118 hP h,he.2.1,he.1.1 L hl,
    direct116 hP (dvd_refl _) hv hx.symm hlay,?_,imageProfile118 hP he L hl⟩
  intro i
  exact (polyProfile118 (u:=u) (v:=v) (i:=i.val)
    (hx.of_dvd (dvd_mul_right _ _))).gcd_eq.trans (hc i)

theorem realizeProfile118 {u v M z : ℕ} {f : triple116 u v}
    {S : Fin 3 → Finset ℕ} {c d : Fin 3 → ℕ}
    {E : ℕ → Fin 3 → ℕ → ℕ}
    (hu : 0<u) (hv : 0<v) (hP : 0<pool114 u v)
    (hm : 0<M) (hd : pool114 u v∣M)
    (h : seedProfile118 f S c d E z)
    (he : curveProfile118 u v (4*u*(v*M)) (valueProfile118 S c d E (4*u*(v*M)))) :
    ∃ w : ℕ, w ≡ z [MOD v*pool114 u v] ∧ ∀ i : Fin 3,
      valueProfile118 S c d E (4*u*(v*M)) i ≡ poly112 w u v i.val [MOD v*M] := by
  let P := pool114 u v
  let L := 2*u*(v*P)
  let N := 4*u*(v*M)
  have hl : 0<L := Nat.mul_pos (Nat.mul_pos (by decide) hu) (Nat.mul_pos hv hP)
  have hn : 0<N := Nat.mul_pos (Nat.mul_pos (by decide) hu) (Nat.mul_pos hv hm)
  have hln : L∣N := Nat.mul_dvd_mul (Nat.mul_dvd_mul (by decide) (dvd_refl u))
    (Nat.mul_dvd_mul (dvd_refl v) hd)
  obtain ⟨hf,_,hr,_,_,_,ha⟩ := h
  have hh (i : Fin 3) : valueProfile118 S c d E N i ≡ poly112 z u v i.val [MOD L] :=
    (reduceProfile118 hl hn hln hr i (fun p hp => ((hf i).2.2.2.2 p hp).1)).trans (ha i)
  obtain ⟨w,hw,hh'⟩ := linearProfile118 hu hn hln (hh 0) (hh 2)
  exact ⟨w,hw,inverseProfile118 hu he hh'⟩

end Stage118
