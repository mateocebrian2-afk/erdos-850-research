import Projection114

/-! All rows at the same lower residue. M may be any common multiple
of v and the prime support of u D E. -/
namespace Stage114
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113
set_option maxHeartbeats 2300000

def pool114 (u v : ℕ) := u*v*(u-v+(v-u))*(2*u+v)

def layer114 (u v M z : ℕ) : Prop :=
  v∣block95 z ∧
  (∀ i : ℕ, i≤2 →
     screen114 (base114 u v i) M (target114 z u v i) ∧
     1<(target114 z u v i).gcd M ∧
     ∀ p : ℕ, p.Prime → p∣M →
       (p∣z+i ↔ p∣z+u*block95 z/v+i)) ∧
  ∀ i j : ℕ, i≤2 → j≤2 → i≠j →
    ((target114 z u v i).gcd M).Coprime ((target114 z u v j).gcd M)

theorem baseDvd114 (u v i : ℕ) : base114 u v i ∣ pool114 u v := by
  unfold base114 pool114
  split_ifs
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  exact dvd_mul_left _ _

theorem upper114 {x y u v M z : ℕ} (hxy : x<y) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x) (hz : x ≡ z [MOD v*M]) :
    v∣block95 z ∧ y ≡ z+u*block95 z/v [MOD M] := by
  have hd := hc.symm.dvd_of_dvd_mul_left (show v∣u*block95 x from ⟨_,he.symm⟩)
  have hP : block95 x ≡ block95 z [MOD v*M] := (hz.mul (hz.add_right 1)).mul (hz.add_right 2)
  have hd' := (hP.dvd_iff (dvd_mul_right _ _)).mp hd
  refine ⟨hd',?_⟩
  have hh : y-x ≡ u*block95 z/v [MOD M] := by
    apply Nat.ModEq.mul_left_cancel' hv.ne'
    rw [he,Nat.mul_div_cancel' (dvd_mul_of_dvd_right hd' _)]
    exact hP.mul_left _
  simpa only [Nat.add_sub_of_le hxy.le] using (hz.of_dvd (dvd_mul_left M v)).add hh

theorem layer114_of_match {x y u v : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hu : 0<u) (hv : 0<v)
    (hc : u.Coprime v) (he : v*(y-x)=u*block95 x)
    {M z : ℕ} (hM : 0<M) (hd : pool114 u v ∣ M) (hz : x ≡ z [MOD v*M]) :
    layer114 u v M z := by
  obtain ⟨hb,hy⟩ := upper114 hxy hv hc he hz
  have ht (i : ℕ) (hi : i≤2) : num112 x y i ≡ target114 z u v i [MOD M] := by
    rw [←(normalize114 hx hxy hs hu hv hc he hi).1]
    exact (project114 hv hz).2
  refine ⟨hb,?_,?_⟩
  · intro i hi
    have hs' := (normalize114 hx hxy hs hu hv hc he hi).2.2
    have hh := ht i hi
    have hBM := (baseDvd114 u v i).trans hd
    refine ⟨(exactScreen114 hM (fun _ _ hp => hp.trans hBM)).mpr ⟨_,hs',hh⟩,?_,?_⟩
    · obtain ⟨h0,h1,_⟩ := row112 hx hxy hs hu hv hc he hi
      obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (by omega : num112 x y i≠1)
      rw [←hh.gcd_eq]
      exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hM)
        (Nat.dvd_gcd hpn ((hs'.2 p hp hpn).trans hBM)))
    intro p hp hpm
    exact ((hz.add_right i).dvd_iff (hpm.trans (dvd_mul_left M v))).symm.trans
      ((hs i hi p hp).trans ((hy.add_right i).dvd_iff hpm))
  intro i j hi hj hne
  rw [←(ht i hi).gcd_eq,←(ht j hj).gcd_eq]
  exact ((separate112 hx hxy hs hi hj hne).1.of_dvd_left (Nat.gcd_dvd_left _ _)).of_dvd_right
    (Nat.gcd_dvd_left _ _)

end Stage114
