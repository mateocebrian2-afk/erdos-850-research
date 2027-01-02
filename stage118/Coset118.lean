import Fiber118
import Attach118
import Quad118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096

def reps118 (u v M z : ℕ) (n : ℕ → ℕ) :=
  ∀ i : ℕ, i≤2 → rep118 (base114 u v i) M (target114 z u v i) (n i)

def meets118 (u v M z C : ℕ) (n : ℕ → ℕ) :=
  ∃ a : ℕ → ℕ, (∀ i : ℕ, i≤2 → kernel118 M (target114 z u v i) (a i)) ∧
    curve118 u v C (fun i => value116 z u v i (n i*a i))

theorem coprime118 {u v M C : ℕ} (hd : pool114 u v∣M) (hc : M.Coprime C) :
    (2*u).Coprime C := by
  apply Nat.Coprime.mul_left (hc.of_dvd_left ((evenPool116 u v).trans hd))
  apply hc.of_dvd_left
  apply dvd_trans _ hd
  unfold pool114
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

theorem meetsOf118 {u v M C z w : ℕ} {n : ℕ → ℕ}
    (hv : 0<v) (hm : 0<M) (hd : pool114 u v∣M) (hC : 0<C) (hc : M.Coprime C)
    (hn : reps118 u v M z n) (hw : w ≡ z [MOD v*M]) (hl : layer114 u v (M*C) w) :
    meets118 u v M z C n := by
  obtain ⟨r,hr⟩ := values116 (Nat.mul_pos hm hC) (hd.trans (dvd_mul_right _ _)) hl
  have H (i : ℕ) : ∃ a : ℕ, i≤2 → kernel118 M (target114 z u v i) a ∧
      value116 z u v i (n i*a) ≡ poly112 w u v i [MOD C] := by
    by_cases hi : i≤2
    · obtain ⟨h0,h1⟩ := hr i hi
      have hh := project114 (i:=i) (u:=u) hv hw
      obtain ⟨a,ha,he⟩ := (fiber118 (r:=r i) hm ((baseDvd114 _ _ _).trans hd) hC hc
        (hn i hi)).mp ⟨_,⟨h0,(h1.of_dvd (dvd_mul_right _ _)).trans hh.2⟩,Nat.ModEq.rfl⟩
      refine ⟨a,fun _ => ⟨ha,?_⟩⟩
      have hwv := hw.of_dvd (dvd_mul_right v M)
      have hp : poly112 w u v i ≡ poly112 z u v i [MOD v] := by
        unfold poly112
        split_ifs
        · exact (((hwv.add_right 1).mul (hwv.add_right 2)).mul_left _).add_right _
        · exact ((hwv.mul (hwv.add_right 2)).mul_left _).add_right _
        exact ((hwv.mul (hwv.add_right 1)).mul_left _).add_right _
      unfold value116
      rw [←hp.gcd_eq]
      exact (he.mul_left _).trans ((valueEq116 h1).of_dvd (dvd_mul_left _ _))
    exact ⟨1,fun h => (hi h).elim⟩
  choose a ha using H
  exact ⟨a,fun i hi => (ha i hi).1,(curvePoint118 hC (coprime118 hd hc) _).mpr
    ⟨w,fun i hi => (ha i hi).2⟩⟩

theorem meetsIff118 {u v M C z : ℕ} {n : ℕ → ℕ} {f : triple116 u v}
    (hv : 0<v) (hm : 0<M) (hd : pool114 u v∣M) (hC : 0<C) (hc : M.Coprime C)
    (hf : anchors116 u v f) (hz : witnessAnchor117 f M z) (hn : reps118 u v M z n) :
    meets118 u v M z C n ↔ ∃ w, w ≡ z [MOD v*M] ∧ witnessAnchor117 f (M*C) w := by
  refine ⟨?_,fun ⟨_,hw,hl⟩ => meetsOf118 hv hm hd hC hc hn hw hl.1⟩
  rintro ⟨a,ha,he⟩
  obtain ⟨x,hx⟩ := (curvePoint118 hC (coprime118 hd hc) _).mp he
  obtain ⟨w,hw,_,hw'⟩ := attach118 hv hm hd hC hc.symm hz.1 (x:=x) (fun i hi =>
    ⟨_,(mult118 (hn i hi) (ha i hi)).1,(mult118 (hn i hi) (ha i hi)).2,hx i hi⟩)
  refine ⟨w,hw,hw',?_⟩
  intro i e d
  have hq := (hf.2 i).2.trans ((baseDvd114 _ _ _).trans hd)
  have he' := ((hc.of_dvd_left hq).pow_left e).dvd_of_dvd_mul_right d
  exact ((project114 hv hw).2.dvd_iff he').mpr (hz.2 i e he')

end Stage118
