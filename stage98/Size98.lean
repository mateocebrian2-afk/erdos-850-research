import Sparse98

/-! The auxiliary modulus and the number of entries are both subpower in y. -/
namespace Stage98
open Stage95
set_option maxHeartbeats 1500000

def listConstant98 (n : ℕ) := let r := 4*n; (r^(r^r))^n*2^r

theorem arrayBound98 {y n : ℕ} (hy : 0<y) (hn : 0<n) {S : Finset ℕ}
    (hs : ∀ a∈S, supported98 (upperRad95 y) a ∧ a<y+3) :
    S.card^n≤listConstant98 n*(y+3) := by
  let r := 4*n
  have hr : 0<r := by unfold r; omega
  obtain ⟨U,_,hu,hv,_⟩ := dyadicBound98 (by omega : 0<y+3) hr
  have hf : upperRad95 y ≤ (U^3)^r := by
    have hh : upperRad95 y ≤ y*(y+1)*(y+2) :=
      Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)
    apply hh.trans
    rw [←pow_mul,mul_comm 3 r,pow_mul,pow_succ,pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have he : r^(upperRad95 y).primeFactors.card ≤ r^(r^r)*U^3 := by
    have h := (primeWeight98 (radPos98 hy) (r^r)).trans (Nat.mul_le_mul_left _ hf)
    apply (Nat.pow_le_pow_iff_left hr.ne').mp
    rw [mul_pow (r^(r^r)) (U^3) r,←pow_mul r (upperRad95 y).primeFactors.card r,←pow_mul r (r^r) r, mul_comm (upperRad95 y).primeFactors.card, mul_comm (r^r) r]
    simpa only [←pow_mul] using h
  have hh : S.card ≤ r^(r^r)*U^4 := by
    apply (supportedCount98 (U:=U) (S:=S) (radPos98 hy) hr
      (fun a ha => ⟨(hs a ha).1,lt_of_lt_of_le (hs a ha).2 hu⟩)).trans
    exact (Nat.mul_le_mul_left U he).trans (by ring_nf; exact le_rfl)
  apply (Nat.pow_le_pow_left hh n).trans
  change _ ≤ (r^(r^r))^n*2^r*(y+3)
  rw [mul_pow (r^(r^r)) (U^4) n,←pow_mul U 4 n,mul_assoc]
  exact Nat.mul_le_mul_left _ hv

theorem compress98 {y F k : ℕ} (hy : 0<y) (hf : 0<F) (hj : ¬joint98 y F k) :
    ∃ S : Finset ℕ, closed98 F (F*k) (y+3) S ∧ barred98 y F k S ∧
      ∀ a∈S, supported98 F a ∧ a<y+3 := by
  classical
  let S := (Finset.range (y+3)).filter (supported98 F)
  have hs (a) (ha : a∈S) : supported98 F a ∧ a<y+3 :=
    ⟨(Finset.mem_filter.mp ha).2,Finset.mem_range.mp (Finset.mem_filter.mp ha).1⟩
  refine ⟨S,⟨?_,fun a ha => ⟨(hs a ha).1.1,(hs a ha).2⟩,?_⟩,?_,hs⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by decide,?_⟩
    exact fun p hp hd => (hp.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  · intro a ha p hp hd hlt
    refine ⟨p*a,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,
      Nat.mul_pos hp.pos (hs a ha).1.1,?_⟩,le_rfl,Nat.ModEq.refl _⟩
    intro q hq h
    exact (hq.dvd_mul.mp h).elim (fun h => h.trans hd) ((hs a ha).1.2 q hq)
  · intro c hc hck hfy
    obtain ⟨i,hi,hl⟩ := canonicalBlocks98 hy hf hj c hc hck hfy
    refine ⟨i,hi,?_⟩
    intro a ha hle he
    have hw := costPotential98 F (F*k) (y+3)
    rw [←hw.2.1 _ _ he] at hl
    exact (not_lt_of_ge ((potentialLe98 hw (hs a ha).1).trans hle)) hl

theorem sparseIff98 {y n : ℕ} (hy : 0<y) (hn : 0<n) :
    (¬∃ x, match98 x y) ↔
      ∃ k, primePower98 k ∧ k^n≤constant98 n*(y+2) ∧
        ∃ S : Finset ℕ, S.card^n≤listConstant98 n*(y+3) ∧
          closed98 (upperRad95 y) (upperRad95 y*k) (y+3) S ∧ barred98 y (upperRad95 y) k S := by
  constructor
  · intro hn'
    obtain ⟨k,hk,hb,_,he⟩ := upperExact98 hy hn
    obtain ⟨S,hs,hc,ha⟩ := compress98 hy (radPos98 hy) (mt he.mpr hn')
    exact ⟨k,hk,hb,S,arrayBound98 hy hn ha,hs,hc⟩
  rintro ⟨k,hk,hb,S,_,hs,hc⟩
  exact (certificateIff98 hy hn).mpr
    ⟨k,hk,hb,_,closedPotential98 hs,sparseBlocks98 hc⟩

end Stage98
