import RowProfile118

namespace Stage118
open Stage95 Stage96 Stage98 Stage106 Stage107 Stage108 Stage109 Stage110 Stage111 Stage112 Stage113 Stage114 Stage115 Stage116 Stage117 Filter
set_option maxHeartbeats 2400000

def jointProfile118 {u v : ℕ} (f : triple116 u v) (S : Fin 3 → Finset ℕ) (c d : Fin 3 → ℕ) :=
  (∀ i : Fin 3, frameProfile118 u v i.val (f i).val (S i) (c i) (d i)) ∧
  ∀ M k : ℕ, 0<M → pool114 u v∣M → ∃ z : ℕ, ∃ n : Fin 3 → ℕ,
    layer114 u v M z ∧ ∀ i : Fin 3, rowProfile118 u v i.val (S i) (c i) (d i) M k z (n i)

theorem jointSelectProfile118 {u v : ℕ} {f : triple116 u v}
    (hv : 0<v) (hP : 0<pool114 u v) (hf : anchors116 u v f)
    (H : ∀ M : ℕ, 0<M → pool114 u v∣M → rooted116 u v f M) :
    ∃ S : Fin 3 → Finset ℕ, ∃ c d : Fin 3 → ℕ, jointProfile118 f S c d := by
  classical
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have ht : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let P := pool114 u v
  have hm (n : ℕ) : 0<P*n.factorial := Nat.mul_pos hP (Nat.factorial_pos n)
  choose z hz using fun n => H _ (hm n) (dvd_mul_right _ _)
  choose a ha using fun n => values116 (hm n) (dvd_mul_right _ _) (hz n).1
  have h (i : Fin 3) := rowSelectProfile118 (a:=fun n => a n i.val) (z:=z) ht hv hP
    (hf.2 i).1 (hf.2 i).2 (fun n => (ha n i.val (by omega)).1)
    (fun n => (ha n i.val (by omega)).2) (fun n => (hz n).2 i)
  choose S c d hs using h
  refine ⟨S,c,d,fun i => (hs i).1,?_⟩
  intro M k hm' hd
  have he : ∀ᶠ n in (l : Filter ℕ), ∀ i : Fin 3, ∃ r : ℕ,
      rowProfile118 u v i.val (S i) (c i) (d i) M k (z n) r :=
    eventually_all.mpr (fun i => (hs i).2 M k hm')
  obtain ⟨n,hn,hs'⟩ := ((precisionProfile118 ht P hm').and he).exists
  choose r hr using hs'
  exact ⟨z n,r,down116 hm' hd hn (hm n) (hz n).1,hr⟩

def apartProfile118 (S : Fin 3 → Finset ℕ) (d : Fin 3 → ℕ) :=
  ∀ i j : Fin 3, ∀ p : ℕ, p.Prime → (p∈S i ∨ p∣d i) → (p∈S j ∨ p∣d j) → i=j

theorem apartSelectProfile118 {u v : ℕ} {f : triple116 u v}
    {S : Fin 3 → Finset ℕ} {c d : Fin 3 → ℕ}
    (hP : 0<pool114 u v) (h : jointProfile118 f S c d) : apartProfile118 S d := by
  let P := pool114 u v
  obtain ⟨z,n,hl,hr⟩ := h.2 P 1 hP (dvd_refl _)
  intro i j p hp hi hj
  have g (t : Fin 3) (ht : p∈S t ∨ p∣d t) :
      p∣(target114 z u v t.val).gcd P := by
    obtain ⟨_,_,hd,_,hs⟩ := h.1 t
    obtain ⟨_,_,_,hn,he,_⟩ := hr t
    have hpt : p∣P := (ht.elim (fun h => (hs p h).2.1) (hd.2 p hp)).trans (baseDvd114 _ _ _)
    refine Nat.dvd_gcd ((he.dvd_iff hpt).mp ?_) hpt
    rcases ht with h|h
    · exact dvd_mul_of_dvd_right (by simpa only [pow_one] using hn p h) _
    exact dvd_mul_of_dvd_left h _
  by_contra he
  have hne : i.val≠j.val := fun h => he (Fin.ext h)
  have hg := Nat.dvd_gcd (g i hi) (g j hj)
  rw [(hl.2.2 i.val j.val (by omega) (by omega) hne).gcd_eq_one] at hg
  exact hp.not_dvd_one hg

end Stage118
