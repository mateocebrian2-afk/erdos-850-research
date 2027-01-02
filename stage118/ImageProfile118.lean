import EulerProfile118
import PeriodicProfile118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Filter
set_option maxHeartbeats 2400000

def valueProfile118 (S : Fin 3 → Finset ℕ) (c d : Fin 3 → ℕ)
    (E : ℕ → Fin 3 → ℕ → ℕ) (M : ℕ) (i : Fin 3) :=
  c i*d i*evalProfile118 (S i) M (E M.totient i)

theorem polyProfile118 {x z u v M i : ℕ} (h : x ≡ z [MOD M]) :
    poly112 x u v i ≡ poly112 z u v i [MOD M] := by
  unfold poly112
  split_ifs
  · exact (((h.add_right 1).mul (h.add_right 2)).mul_left _).add_right _
  · exact ((h.mul (h.add_right 2)).mul_left _).add_right _
  exact ((h.mul (h.add_right 1)).mul_left _).add_right _

theorem imageProfile118 {u v : ℕ}
    {S : Fin 3 → Finset ℕ} {c d : Fin 3 → ℕ} {X : ℕ → ℕ} {E : ℕ → Fin 3 → ℕ → ℕ}
    (hP : 0<pool114 u v) (h : periodicData118 (u:=u) (v:=v) S c d X E)
    (M : ℕ) (hm : 0<M) (i : Fin 3) :
    valueProfile118 S c d E M i ≡ poly112 (X M) u v i.val [MOD M] := by
  have ht := Nat.totient_pos.mpr hm
  have hm' := Nat.mul_pos hm ht
  obtain ⟨z,n,hz,_,hw⟩ := h.2.2 _ _ M (Nat.mul_pos hP hm) (dvd_mul_right _ _) hm'
  obtain ⟨⟨_,hn,hs,hd,_,he,_⟩,hr⟩ := hw i
  have hx := (hz.of_dvd (dvd_mul_right _ _)).trans (h.1.2 M _ hm hm' (dvd_mul_right _ _))
  have hg (p : ℕ) (hp : p ∈ S i) :
      (n i).factorization p ≡ E M.totient i p [MOD M.totient] :=
    ((hr p hp).of_dvd (dvd_mul_left _ _)).trans
      ((h.2.1 i p).2 M.totient _ ht hm' (dvd_mul_left _ _))
  have hh := productProfile118 hm hn hs hd hg
  exact (hh.mul_left (c i*d i)).trans ((he.of_dvd (dvd_mul_left _ _)).trans (polyProfile118 hx))

theorem startProfile118 {u v : ℕ}
    {S : Fin 3 → Finset ℕ} {c d : Fin 3 → ℕ} {X : ℕ → ℕ} {E : ℕ → Fin 3 → ℕ → ℕ}
    (hv : 0<v) (h : periodicData118 (u:=u) (v:=v) S c d X E)
    (M : ℕ) (hm : 0<M) (hd : pool114 u v∣M) :
    layer114 u v M (X (v*M)) ∧ ∀ i : Fin 3, (poly112 (X (v*M)) u v i.val).gcd v=c i := by
  obtain ⟨z,_,hz,hl,hr⟩ := h.2.2 M _ 1 hm hd (Nat.mul_pos hv hm)
  refine ⟨direct116 hm hd hv hz hl,?_⟩
  intro i
  exact (polyProfile118 (u:=u) (v:=v) (i:=i.val)
    (hz.of_dvd (dvd_mul_right _ _))).gcd_eq.symm.trans (hr i).1.1

end Stage118
