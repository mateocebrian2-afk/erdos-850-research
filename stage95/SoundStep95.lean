import Slide95
import TrialSound94
import Reverse95

namespace Stage95
open Stage90 Stage91
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

private theorem radStepDvd {x d : ℕ} (hx : 0<x) (hd : 0<d)
    (hs : ∀ p : ℕ, p.Prime → p∣x → p∣d) (hr : radStep95 x ≠ 0) : radStep95 x ∣ d := by
  unfold radStep95 at *
  cases h : Stage94.trial94 3000 x 2 with
  | none => simp [h] at hr
  | some qs =>
    obtain ⟨hn,hqs⟩ := Stage94.trialSound94 hx (le_refl _) (fun _ hp _ => hp.two_le) h
    have hprodq : qs.foldr (· * ·) 1 = qs.prod := by
      clear * - qs
      induction qs <;> simp_all
    have hprod : (∏ p ∈ qs.toFinset, p) = qs.prod := by
      rw [List.prod_toFinset _ hn]
      simp
    have hsub : qs.toFinset ⊆ d.primeFactors := by
      intro p hp
      obtain ⟨hp',hpx⟩ := (hqs p).mp (List.mem_toFinset.mp hp)
      exact Nat.mem_primeFactors.mpr ⟨hp',hs p hp' hpx,hd.ne'⟩
    simp only [hprodq,←hprod]
    exact (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd d)

private theorem extract95 {k u x : ℕ} (hu : x ≤ u) (hv : u < x+k)
    (h : scanStep95 k x (radStep95 x) (radStep95 (x+1)) = true) :
    rowStep95 u (radStep95 u) (radStep95 (u+1)) (radStep95 (u+2)) = true := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    rw [scanStep95] at h
    rw [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hu with rfl|hl
    · exact h.1
    exact ih (x:=x+1) hl (by omega) h.2

private theorem rejectStep {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (h : rowStep95 x (radStep95 x) (radStep95 (x+1)) (radStep95 (x+2)) = true)
    (hb : y-x ≤ maxStep95 x)
    (hc : ∀ i : ℕ, i≤2 → y+i ∣ (x+i)^5) : False := by
  let m := ((radStep95 x).lcm (radStep95 (x+1))).lcm (radStep95 (x+2))
  simp only [rowStep95,Bool.and_eq_true,bne_iff_ne] at h
  have hm : 0 < m := Nat.pos_of_ne_zero h.1
  have hd : 0 < y-x := by omega
  have hrad (i : ℕ) (hi : i ≤ 2) (hm' : radStep95 (x+i) ∣ m) : radStep95 (x+i) ∣ y-x := by
    refine radStepDvd (by omega) hd ?_ (Nat.pos_of_dvd_of_pos hm' hm).ne'
    intro p hp hpx
    have d := Nat.dvd_sub ((hs i hi p hp).mp hpx) hpx
    rwa [show y+i-(x+i)=y-x by omega] at d
  have hM : m∣y-x := Nat.lcm_dvd
    (Nat.lcm_dvd (hrad 0 (by decide) ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_left _ _)))
      (hrad 1 (by decide) ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_left _ _))))
    (hrad 2 (by decide) (Nat.dvd_lcm_right _ _))
  obtain ⟨n,hn⟩ := hM
  have hn0 : 0 < n := Nat.pos_of_mul_pos_left (show 0<m*n by rw [←hn];exact hd)
  have hnU : n ≤ maxStep95 x / m := (Nat.le_div_iff_mul_le hm).mpr
    (by rw [mul_comm,←hn];exact hb)
  have hn' : n ∈ List.range' 1 (maxStep95 x / m) := List.mem_range'.mpr ⟨n-1,by omega,by omega⟩
  have hfinal := List.all_eq_true.mp h.2 n hn'
  change (x^5%(x+m*n) != 0 || (x+1)^5%(x+m*n+1) != 0 || (x+2)^5%(x+m*n+2) != 0) = true at hfinal
  rw [←hn,Nat.add_sub_of_le hxy.le] at hfinal
  simp only [Nat.mod_eq_zero_of_dvd (show y∣x^5 from hc 0 (by decide)),Nat.mod_eq_zero_of_dvd (hc 1 (by decide)),
    Nat.mod_eq_zero_of_dvd (hc 2 (by decide)),bne_self_eq_false,Bool.or_self] at hfinal
  contradiction

/-- Small lower entries cannot support a uniform cap of five, even with arbitrary decreases. -/
theorem finiteStep95 {x y : ℕ} (hx : 0<x) (hxy : x<y) (hx' : x<7573500)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (hc : ∀ i : ℕ, i≤2 → y+i ∣ (x+i)^5) (tab : allStep95 = true) : False := by
  have hY : y-x ≤ 7573500*(x+1) := by
    rcases le_total (y+1) ((x+1)^2) with hy|hy
    · have h := Nat.mul_le_mul_right (x+1) (show x+1≤7573500 by omega)
      rw [pow_two] at hy
      omega
    have h := growth91 hx hy (by decide : 0<1)
      (fun i hi => by rw [one_mul]; exact hc i hi) (hs 0 (by decide) 2 Nat.prime_two).mpr
    omega
  have hb : y-x ≤ maxStep95 x := by
    unfold maxStep95
    split
    · have h : y ≤ x^5 := Nat.le_of_dvd (by positivity) (hc 0 (by decide))
      exact le_min (by omega) hY
    exact hY
  exact rejectStep hx hxy hs (extract95 (x:=1) (k:=7573499) hx hx' tab) hb hc

end Stage95
#print axioms Stage95.finiteStep95
