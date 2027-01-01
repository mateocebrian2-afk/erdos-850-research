import Normalize83
import DataProof83
import Pass83
import Sieve83

namespace Stage83
set_option maxHeartbeats 1500000

/-- A tuple at the final level which would refute the desired residue. -/
structure Bad83 (A D R U : ℕ) : Prop where
  hd : D<665280/6
  hr : R<665280/6
  hu : U<665280
  hodd : D%2=1
  hd3 : D%3≠0
  hue : U%2=0
  hu3 : U%3≠0
  bad : U%8≠6
  fields : Local83 665280 A D R U

def project83 (M D R U : ℕ) : Row83 :=
  ⟨D%(M/6), R%(M/6), U%M⟩

/-- Every test on a projected counterexample returns true. -/
theorem acceptSound83 {A D R U N : ℕ} (B : Bad83 A D R U)
    (hn : N ∈ [36,180,360,2520,5040,15120,166320,332640,665280])
    (h0 : 0<N) (h36 : 36∣N) (htop : N∣665280) :
    accept83 N (prepare83 A N) (project83 N D R U) = true := by
  have H := reduceLocal83 h0 h36 htop B.hodd B.fields
  have hodd : D%(N/6)%2=1 := (Nat.mod_mod_of_dvd _ (show 2∣N/6 by omega)).trans B.hodd
  have hd3 : D%(N/6)%3≠0 := by
    rw [Nat.mod_mod_of_dvd D (show 3∣N/6 by omega)]; exact B.hd3
  have hue : U%N%2=0 := (Nat.mod_mod_of_dvd U (show 2∣N by omega)).trans B.hue
  have hu3 : U%N%3≠0 := by
    rw [Nat.mod_mod_of_dvd U (show 3∣N by omega)]; exact B.hu3
  have hbad : N%8≠0 ∨ U%N%8≠6 := by
    by_cases h : 8∣N
    · right; rw [Nat.mod_mod_of_dvd U h]; exact B.bad
    · left; exact mt Nat.dvd_iff_mod_eq_zero.mpr h
  simp only [accept83,project83,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    Bool.or_eq_true,List.all_eq_true]
  refine ⟨⟨⟨⟨⟨hodd,hd3⟩,hue⟩,hu3⟩,hbad⟩,?_⟩
  intro F hF
  obtain ⟨⟨l,g⟩,hm,hf⟩ := List.mem_filterMap.mp hF
  obtain ⟨hl,hl5,hmax,hdiv⟩ := dataValid83 hn hm
  dsimp only at hf
  split at hf
  · rename_i htest
    simp only [Bool.and_eq_true,bne_iff_ne] at htest
    obtain rfl := Option.some.inj hf
    exact passSound83 hl hl5 htest.1 htest.2 hodd (H l hl hl5 hmax hdiv)
  · contradiction

theorem liftDigit83 (x m f : ℕ) (hm : 0<m) (hf : 0<f) :
    ∃ i ∈ List.range f, x%m + m*i = x%(m*f) := by
  refine ⟨x%(m*f)/m,List.mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr ?_),?_⟩
  · rw [mul_comm f m]
    exact Nat.mod_lt _ (Nat.mul_pos hm hf)
  · rw [← Nat.mod_mod_of_dvd x (dvd_mul_right m f), Nat.mod_add_div]

theorem expandSound83 {M f : ℕ} (D R U : ℕ) (hm : 0<M) (hf : 0<f) (h6 : 6∣M) :
    project83 (M*f) D R U ∈ expand83 M f (project83 M D R U) := by
  have hdiv : M*f/6=M/6*f := by
    obtain ⟨v,rfl⟩ := h6
    rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0<6),
      Nat.mul_div_cancel_left _ (by decide : 0<6)]
  obtain ⟨i,hi,ei⟩ := liftDigit83 D (M/6) f (by omega) hf
  obtain ⟨j,hj,ej⟩ := liftDigit83 R (M/6) f (by omega) hf
  obtain ⟨k,hk,ek⟩ := liftDigit83 U M f hm hf
  exact List.mem_flatMap.mpr ⟨i,hi,List.mem_flatMap.mpr ⟨j,hj,
    List.mem_map.mpr ⟨k,hk,by simp only [project83,hdiv,ei,ej,ek]⟩⟩⟩

theorem stepSound83 {A D R U M f : ℕ} {xs : List Row83} (B : Bad83 A D R U)
    (hm : 0<M) (hf : 0<f) (h6 : 6∣M)
    (hn : M*f ∈ [36,180,360,2520,5040,15120,166320,332640,665280])
    (h36 : 36∣M*f) (htop : M*f∣665280)
    (hi : project83 M D R U ∈ xs) :
    project83 (M*f) D R U ∈ step83 A M f xs :=
  List.mem_flatMap.mpr ⟨_,hi,List.mem_filter.mpr
    ⟨expandSound83 D R U hm hf h6,acceptSound83 B hn (Nat.mul_pos hm hf) h36 htop⟩⟩

end Stage83
#print axioms Stage83.stepSound83
