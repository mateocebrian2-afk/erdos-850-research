import Nodes38
namespace Cubic850.N38
open Finset Polynomial
noncomputable section

def block (m : ℕ) (e : ℚ) (k : ℕ) : ℚ :=
  ∏ i ∈ range k, ((m:ℚ)*((i:ℚ)+1)+e)

def tailBlock (m : ℕ) (e : ℚ) (n k : ℕ) : ℚ :=
  ∏ i ∈ range k, ((m:ℚ)*((n:ℚ)-i)+e)

theorem reverseBlock (m : ℕ) (e : ℚ) (j : ℕ) :
    tailBlock m e j j = block m e j := by
  unfold tailBlock block
  rw [← prod_range_reflect (fun i : ℕ => (m:ℚ)*((i:ℚ)+1)+e) j]
  apply prod_congr rfl
  intro i hi
  have H : ((j-1-i:ℕ):ℚ)+1 = (j:ℚ)-i := by
    have h : i<j := mem_range.mp hi
    push_cast [Nat.cast_sub (show i≤j-1 by omega),Nat.cast_sub (show 1≤j by omega)]
    ring
  rw [H]

theorem tailBlockCombine (m : ℕ) (e : ℚ) {n k : ℕ} (hk : k≤n) :
    tailBlock m e n k * block m e (n-k) = block m e n := by
  have hn : n=n-k+k := by omega
  unfold tailBlock block
  have H := prod_range_add (fun i : ℕ => (m:ℚ)*((i:ℚ)+1)+e) (n-k) k
  rw [← hn] at H
  rw [H,mul_comm]
  congr 1
  simp only [Nat.cast_add]
  rw [← prod_range_reflect (fun i : ℕ => (m:ℚ)*(((n-k:ℕ):ℚ)+(i:ℚ)+1)+e) k]
  apply prod_congr rfl
  intro i hi
  have hh : i<k := mem_range.mp hi
  push_cast [Nat.cast_sub hk,Nat.cast_sub (show i≤k-1 by omega),Nat.cast_sub (show 1≤k by omega)]
  ring

theorem eraseRangeSplit {n j : ℕ} (hj : j≤n) :
    (range (n+1)).erase j = range j ∪ (range (n-j)).image (fun k => j+1+k) := by
  ext i
  simp only [mem_erase,mem_range,mem_union,mem_image]
  constructor
  · intro ⟨hne,hi⟩
    by_cases h : i<j
    · exact Or.inl h
    · exact Or.inr ⟨i-(j+1),by omega,by omega⟩
  · rintro (hi|⟨k,hk,h⟩) <;> omega

theorem splitRangeDisjoint {n j : ℕ} :
    Disjoint (range j) ((range (n-j)).image (fun k => j+1+k)) := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  obtain ⟨k,hk,he⟩ := mem_image.mp hi'
  have := mem_range.mp hi
  omega

theorem prodCross (m : ℕ) (e : ℚ) {n j : ℕ} (hj : j≤n) :
    (∏ k ∈ range (n+1), ((m:ℚ)*((j:ℚ)-k)+e)) =
      block m e j * e * ((-1:ℚ)^(n-j)*block m (-e) (n-j)) := by
  have E : n+1=j+1+(n-j) := by omega
  rw [E,prod_range_add,prod_range_succ]
  have hmid : (m:ℚ)*((j:ℚ)-(j:ℚ))+e=e := by ring
  rw [hmid]
  change tailBlock m e j j * e * _ = _
  rw [reverseBlock]
  congr 1
  unfold block
  rw [show (-1:ℚ)^(n-j) = ∏ _i ∈ range (n-j), (-1:ℚ) by simp, ← prod_mul_distrib]
  apply prod_congr rfl
  intro k hk
  push_cast
  ring

theorem prodSame (m : ℕ) {n j : ℕ} (hj : j≤n) :
    (∏ k ∈ (range (n+1)).erase j, (m:ℚ)*((j:ℚ)-k)) =
      block m 0 j * ((-1:ℚ)^(n-j)*block m 0 (n-j)) := by
  rw [eraseRangeSplit hj,prod_union splitRangeDisjoint,prod_image (by
    intro x hx y hy he;change j+1+x=j+1+y at he;omega)]
  have H : (∏ k∈range j,(m:ℚ)*((j:ℚ)-k))=block m 0 j := by
    simpa [tailBlock] using reverseBlock m 0 j
  rw [H]
  congr 1
  unfold block
  rw [show (-1:ℚ)^(n-j) = ∏ _i ∈ range (n-j), (-1:ℚ) by simp, ← prod_mul_distrib]
  apply prod_congr rfl
  intro k hk
  push_cast
  ring

theorem blockZero (m k : ℕ) : block m 0 k=(m:ℚ)^k*(k.factorial:ℚ) := by
  unfold block
  simp only [add_zero,prod_mul_distrib,prod_const,card_range]
  congr 1
  rw [Nat.factorial_eq_prod_range_add_one,Nat.cast_prod]
  simp

/-- Product of all differences from a left-row node.
The actual second row is retained, not replaced by a formal Padé ansatz. -/
def denom (m n x : ℕ) : ℚ := ∏ y ∈ (nodes m n).erase x, ((x:ℚ)-(y:ℚ))

theorem denomRow {m n j r s : ℕ} (hm : 0<m) (hj : j≤n)
    (hd : Disjoint (row m n r) (row m n s)) :
    (∏ y ∈ ((row m n r ∪ row m n s).erase (m*j+r)), (((m*j+r:ℕ):ℚ)-(y:ℚ))) =
      (block m 0 j * ((-1:ℚ)^(n-j)*block m 0 (n-j))) *
      (block m ((r:ℚ)-s) j * ((r:ℚ)-s) *
      ((-1:ℚ)^(n-j)*block m (-((r:ℚ)-s)) (n-j))) := by
  have H : m*j+r ∈ row m n r := mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩
  have H' : m*j+r ∉ row m n s := fun hs => (Finset.disjoint_left.mp hd H hs)
  rw [erase_union_distrib,erase_eq_of_notMem H',prod_union (hd.mono_left (erase_subset _ _))]
  have E : (row m n r).erase (m*j+r) = ((range (n+1)).erase j).image (fun i => m*i+r) := by
    exact (image_erase (rowInj hm) _ _).symm
  rw [E,prod_image (rowInj hm).injOn]
  unfold row
  rw [prod_image (rowInj hm).injOn]
  have E1 (i : ℕ) : (((m*j+r:ℕ):ℚ)-((m*i+r:ℕ):ℚ))=(m:ℚ)*((j:ℚ)-i) := by push_cast; ring
  have E2 (i : ℕ) : (((m*j+r:ℕ):ℚ)-((m*i+s:ℕ):ℚ))=(m:ℚ)*((j:ℚ)-i)+((r:ℚ)-s) := by push_cast; ring
  simp_rw [E1,E2]
  rw [prodSame m hj,prodCross _ _ hj]

theorem signSquare (k : ℕ) : (-1:ℚ)^k * (-1:ℚ)^k=1 := by
  rw [←pow_add,←two_mul,pow_mul]
  norm_num

theorem denomLeft {m n j : ℕ} (hm : 2≤m) (hj : j≤n) :
    denom m n (m*j) = -(m:ℚ)^n*(j.factorial:ℚ)*((n-j).factorial:ℚ)*
      block m (-1) j * block m 1 (n-j) := by
  have E := denomRow (m:=m) (n:=n) (j:=j) (r:=0) (s:=1) (by omega) hj (rowDisjoint hm)
  simp only [add_zero,Nat.cast_zero,Nat.cast_one,zero_sub,neg_neg] at E
  change denom m n (m*j) = _ at E
  rw [E,blockZero,blockZero]
  have Hpow : (m:ℚ)^j*(m:ℚ)^(n-j)=(m:ℚ)^n := by rw [←pow_add,show j+(n-j)=n by omega]
  calc
    _ = -( (m:ℚ)^j*(m:ℚ)^(n-j)) * (j.factorial:ℚ)*((n-j).factorial:ℚ) *
      block m (-1) j * block m 1 (n-j) * ((-1:ℚ)^(n-j)*(-1:ℚ)^(n-j)) := by ring
    _ = _ := by rw [signSquare,Hpow,mul_one]

theorem denomRight {m n j : ℕ} (hm : 2≤m) (hj : j≤n) :
    denom m n (m*j+1) = (m:ℚ)^n*(j.factorial:ℚ)*((n-j).factorial:ℚ)*
      block m 1 j * block m (-1) (n-j) := by
  have E := denomRow (m:=m) (n:=n) (j:=j) (r:=1) (s:=0) (by omega) hj (rowDisjoint hm).symm
  simp only [Nat.cast_zero,Nat.cast_one,sub_zero] at E
  rw [union_comm] at E
  change denom m n (m*j+1)=_ at E
  rw [E,blockZero,blockZero]
  have Hpow : (m:ℚ)^j*(m:ℚ)^(n-j)=(m:ℚ)^n := by rw [←pow_add,show j+(n-j)=n by omega]
  calc
    _ = ((m:ℚ)^j*(m:ℚ)^(n-j)) * (j.factorial:ℚ)*((n-j).factorial:ℚ) *
      block m 1 j * block m (-1) (n-j) * ((-1:ℚ)^(n-j)*(-1:ℚ)^(n-j)) := by ring
    _ = _ := by rw [signSquare,Hpow,mul_one]

end
end Cubic850.N38
#print axioms Cubic850.N38.denomLeft
#print axioms Cubic850.N38.denomRight
