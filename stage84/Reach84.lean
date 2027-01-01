import Reach83
import DataProof84
import Pass84
import Sieve84
import Nonzero84

namespace Stage84
open Stage83
set_option maxHeartbeats 1500000

/-- B represents the primitive part of m scaled by a unit. -/
structure Bad84 (A D B R U : ℕ) : Prop where
  hg : Nat.gcd B 221760 ≤ 100
  hb : B ≡ 1 [MOD D]
  hue : U%2=0
  hu3 : U%3≠0
  bad : U%8≠6
  four : U%8≠4 ∨ U%32=4 ∨ (A=5 ∧ U%32=12)
  fields : Good84 1330560 A D B R U

theorem acceptSound84 {A D B R U N : ℕ} (H : Bad84 A D B R U)
    (hn : N ∈ [36,180,360,2520,5040,15120,166320,332640,665280,1330560])
    (h0 : 0<N) (h36 : 36∣N) (htop : N∣1330560) (hL : N/6∣221760) :
    accept84 N D (prepare84 A D N) (project83 N B R U) = true := by
  have Hf := reduceGood84 h0 (by omega) htop H.fields
  have hue : U%N%2=0 := (Nat.mod_mod_of_dvd U (show 2∣N by omega)).trans H.hue
  have hu3 : U%N%3≠0 := by
    rw [Nat.mod_mod_of_dvd U (show 3∣N by omega)]; exact H.hu3
  have hbad : N%8≠0 ∨ U%N%8≠6 := by
    by_cases h : 8∣N
    · right; rw [Nat.mod_mod_of_dvd U h]; exact H.bad
    · left; exact mt Nat.dvd_iff_mod_eq_zero.mpr h
  have hb : B%(N/6)%Nat.gcd D (N/6) = 1%Nat.gcd D (N/6) := by
    rw [Nat.mod_mod_of_dvd B (Nat.gcd_dvd_right _ _)]
    exact H.hb.of_dvd (Nat.gcd_dvd_left _ _)
  have hg : Nat.gcd (B%(N/6)) (N/6) ≤ 100 := by
    rw [← Nat.gcd_rec (N/6) B,Nat.gcd_comm]
    have hdiv : Nat.gcd B (N/6) ∣ Nat.gcd B 221760 :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hL)
    exact (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by decide)) hdiv).trans H.hg
  simp only [accept84,project83,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨hue,hu3⟩,hbad⟩,hb⟩,hg⟩,?_⟩
  intro F hF
  obtain ⟨⟨l,g⟩,hm,hf⟩ := List.mem_filterMap.mp hF
  obtain ⟨hl,hl5,hmax,hdiv⟩ := dataValid84 hn hm
  dsimp only at hf
  split at hf
  · rename_i htest
    simp only [Bool.and_eq_true,bne_iff_ne] at htest
    obtain rfl := Option.some.inj hf
    exact passSound84 hl hl5 htest.1 htest.2 (Hf l hl hl5 hmax hdiv)
  · contradiction

theorem stepSound84 {A D B R U M f : ℕ} {xs : List Row83} (H : Bad84 A D B R U)
    (hm : 0<M) (hf : 0<f) (h6 : 6∣M)
    (hn : M*f ∈ [36,180,360,2520,5040,15120,166320,332640,665280,1330560])
    (h36 : 36∣M*f) (htop : M*f∣1330560) (hL : M*f/6∣221760)
    (hi : project83 M B R U ∈ xs) :
    project83 (M*f) B R U ∈ step84 A D M f xs :=
  List.mem_flatMap.mpr ⟨_,hi,List.mem_filter.mpr
    ⟨expandSound83 B R U hm hf h6,acceptSound84 H hn (Nat.mul_pos hm hf) h36 htop hL⟩⟩

theorem rowsSound84 {A D B R U : ℕ} (H : Bad84 A D B R U) :
    project83 1330560 B R U ∈ rows84 A D := by
  have h0 : project83 6 B R U ∈ seed83 := by
    exact List.mem_map.mpr ⟨U%6,List.mem_range.mpr (Nat.mod_lt _ (by decide)),by simp [project83,Nat.mod_one]⟩
  have h1 := stepSound84 H (M:=6) (f:=6) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h0
  have h2 := stepSound84 H (M:=36) (f:=5) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h1
  have h3 := stepSound84 H (M:=180) (f:=2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h2
  have h4 := stepSound84 H (M:=360) (f:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h3
  have h5 := stepSound84 H (M:=2520) (f:=2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h4
  have h6 := stepSound84 H (M:=5040) (f:=3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h5
  have h7 := stepSound84 H (M:=15120) (f:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h6
  have h8 := stepSound84 H (M:=166320) (f:=2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h7
  have h9 := stepSound84 H (M:=332640) (f:=2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h8
  have h10 := stepSound84 H (M:=665280) (f:=2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h9
  unfold rows84
  refine List.mem_filter.mpr ⟨h10,?_⟩
  simp only [project83, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
    Nat.mod_mod_of_dvd U (by decide : 8∣1330560),Nat.mod_mod_of_dvd U (by decide : 32∣1330560)]
  rcases H.four with h|h|h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

def Check84 : Prop := ∀ A D : ℕ, (A=1 ∨ A=5) →
  D ∈ [1,5,7,11,35,55,77,385] → empty84 A D = true

theorem noBad84 {A D B R U : ℕ} (H : Bad84 A D B R U)
    (ha : A=1 ∨ A=5) (hd : D ∈ [1,5,7,11,35,55,77,385]) (hs : Check84) : False := by
  have hrow := rowsSound84 H
  have hnil : rows84 A D = [] := List.isEmpty_iff.mp (hs A D ha hd)
  rw [hnil] at hrow
  exact List.not_mem_nil hrow

end Stage84
#print axioms Stage84.noBad84
