import DataProof88
import Pass88
import Sieve88
import Project88
import Reach83

namespace Stage88
open Stage84
set_option maxHeartbeats 1500000

structure Witness88 (A B d u R T : ℕ) : Prop where
  ht : 8 ∣ T
  ht3 : ¬3 ∣ T
  hdiv : 3 ∣ d → 77 ≤ u ∧ T+u ≡ 1 [MOD 2661120]
  h1 : A=1 → T%256 = (96*u)%256 ∨ T%256=0
  h5 : A=5 → T%64 = (24*u)%64 ∨ T%64=0
  fields : Good88 2661120 500000 A B d u R T

private theorem modReduce88 {m n T r : ℕ} (h : T%m=r%m ∨ T%m=0) :
    (T%n)%Nat.gcd n m=0 ∨ (T%n)%Nat.gcd n m=r%Nat.gcd n m := by
  rw [Nat.mod_mod_of_dvd T (Nat.gcd_dvd_left _ _)]
  rw [←Nat.mod_mod_of_dvd T (Nat.gcd_dvd_right n m),
      ←Nat.mod_mod_of_dvd r (Nat.gcd_dvd_right n m)]
  rcases h with h|h
  · exact Or.inr (by rw [h])
  · exact Or.inl (by rw [h, Nat.zero_mod])

theorem shiftSound88 {A B d u R T N : ℕ} (H : Witness88 A B d u R T)
    (h24 : 24∣N) (htop : N∣2661120) :
    shiftTest88 A d u N (T%N) = true := by
  simp only [shiftTest88,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    Bool.or_eq_true,decide_eq_true_eq]
  have h8 : T%N%8=0 := by
    rw [Nat.mod_mod_of_dvd T (by omega : 8∣N)]
    exact Nat.mod_eq_zero_of_dvd H.ht
  have h3 : T%N%3≠0 := by
    rw [Nat.mod_mod_of_dvd T (by omega : 3∣N)]
    exact mt Nat.dvd_iff_mod_eq_zero.mpr H.ht3
  refine ⟨⟨⟨⟨h8,h3⟩,?_⟩,?_⟩,?_⟩
  · by_cases h : d%3=0
    · obtain ⟨hu,he⟩ := H.hdiv (Nat.dvd_iff_mod_eq_zero.mpr h)
      exact Or.inr ⟨hu,by rw [Nat.mod_add_mod]; exact he.of_dvd htop⟩
    · exact Or.inl h
  · by_cases h : A=1
    · rcases modReduce88 (n:=N) (H.h1 h) with e|e
      · exact Or.inl (Or.inr e)
      · exact Or.inr e
    · exact Or.inl (Or.inl h)
  · by_cases h : A=5
    · rcases modReduce88 (n:=N) (H.h5 h) with e|e
      · exact Or.inl (Or.inr e)
      · exact Or.inr e
    · exact Or.inl (Or.inl h)

theorem fieldsSound88 {A B d u R T N : ℕ} (H : Witness88 A B d u R T)
    (hn : N ∈ [24,48,240,720,5040,15120,166320,332640,665280,1330560,2661120])
    (h24 : 24∣N) (htop : N∣2661120) :
    ((bank88 N).map (tune88 A d u)).all
      (fun E => pass84 E B (R%(N/6)) (T%N)) = true := by
  have Hf := reduceGood88 (by omega : 6∣N) htop H.fields
  apply List.all_eq_true.mpr
  intro F hF
  obtain ⟨E,hE,rfl⟩ := List.mem_map.mp hF
  obtain ⟨⟨l,g⟩,hm,hf⟩ := List.mem_filterMap.mp hE
  obtain ⟨hl,hl5,hmax,hdiv⟩ := dataValid88 hn hm
  simp only [ready88] at hf
  split at hf
  · rename_i htest
    simp only [Bool.and_eq_true,bne_iff_ne] at htest
    obtain rfl := Option.some.inj hf
    exact passSound88 hl hl5 htest.1 htest.2 (Hf l hl hl5 hmax hdiv)
  · contradiction

def proj88 (N R T : ℕ) : Row88 := (R%(N/6),T%N)

theorem stepSound88 {A B d u R T M f : ℕ} {xs : List Row88} (H : Witness88 A B d u R T)
    (hm : 0<M) (hf : 0<f) (h6 : 6∣M)
    (hn : M*f ∈ [24,48,240,720,5040,15120,166320,332640,665280,1330560,2661120])
    (h24 : 24∣M*f) (htop : M*f∣2661120)
    (hi : proj88 M R T ∈ xs) :
    proj88 (M*f) R T ∈ step88 A B d u M f (bank88 (M*f)) xs := by
  have hdiv : M*f/6=M/6*f := by
    obtain ⟨v,rfl⟩ := h6
    rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0<6),
      Nat.mul_div_cancel_left _ (by decide : 0<6)]
  have he : xs.isEmpty=false := by
    cases xs with
    | nil => contradiction
    | cons => rfl
  obtain ⟨j,hj,ej⟩ := Stage83.liftDigit83 R (M/6) f (by omega) hf
  obtain ⟨k,hk,ek⟩ := Stage83.liftDigit83 T M f hm hf
  rw [step88,he,if_neg (by decide)]
  apply List.mem_flatMap.mpr
  refine ⟨_,hi,List.mem_flatMap.mpr ⟨k,hk,?_⟩⟩
  simp only [proj88,ek,shiftSound88 H h24 htop,if_true]
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j,hj,?_⟩,?_⟩
  · simp only [hdiv,ej]
  · exact fieldsSound88 H hn h24 htop


theorem rowsSound88 {A B d u R T : ℕ} (H : Witness88 A B d u R T) :
    proj88 2661120 R T ∈ rows88 A B d u := by
  have h0 : proj88 6 R T ∈ seed88 := by
    exact List.mem_map.mpr ⟨T%6,List.mem_range.mpr (Nat.mod_lt _ (by decide)),by simp [proj88, Nat.mod_one]⟩
  have h1 := stepSound88 H (M:=6) (f:=4) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h0
  have h2 := stepSound88 H (M:=24) (f:=2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h1
  have h3 := stepSound88 H (M:=48) (f:=5) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h2
  have h4 := stepSound88 H (M:=240) (f:=3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h3
  have h5 := stepSound88 H (M:=720) (f:=7) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h4
  have h6 := stepSound88 H (M:=5040) (f:=3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h5
  have h7 := stepSound88 H (M:=15120) (f:=11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h6
  have h8 := stepSound88 H (M:=166320) (f:=2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h7
  have h9 := stepSound88 H (M:=332640) (f:=2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h8
  have h10 := stepSound88 H (M:=665280) (f:=2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h9
  have h11 := stepSound88 H (M:=1330560) (f:=2) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h10
  exact h11

end Stage88
#print axioms Stage88.rowsSound88
