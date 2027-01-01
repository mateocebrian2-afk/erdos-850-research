import Spread99
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-! A square packing argument for signed coefficients of the same parity. -/
namespace Stage102
set_option maxHeartbeats 1500000

private theorem signedSquare102 {M N H : ℕ} (hm : 0<M) (hn : 0<N)
    (hh : M*N<H*H) (C : ℤ) :
    ∃ r t : ℤ, (r≠0 ∨ t≠0) ∧ |r*C+t*N| < (H:ℤ) ∧
      |r*C+t*N+r*M| < (H:ℤ) := by
  let T := Finset.range H ×ˢ Finset.range H
  let S := Finset.range M ×ˢ Finset.range N
  have hc : S.card<T.card := by
    simpa only [S,T,Finset.card_product,Finset.card_range] using hh
  let d (z : ℕ × ℕ) := (z.1:ℤ)-z.2
  let a (z : ℕ × ℕ) := d z / M
  let e (z : ℕ × ℕ) := (z.2:ℤ)-a z*C
  let b (z : ℕ × ℕ) := e z / N
  let f (z : ℕ × ℕ) := ((d z % M).toNat,(e z % N).toNat)
  have hm' : 0<(M:ℤ) := by omega
  have hn' : 0<(N:ℤ) := by omega
  have hf : Set.MapsTo f T S := by
    intro z _
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,Finset.mem_range.mpr ?_⟩
    · exact (Int.toNat_lt (Int.emod_nonneg _ hm'.ne')).mpr (Int.emod_lt_of_pos _ hm')
    exact (Int.toNat_lt (Int.emod_nonneg _ hn'.ne')).mpr (Int.emod_lt_of_pos _ hn')
  obtain ⟨x,hx,y,hy,hxy,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hf
  simp only [T,Finset.mem_product,Finset.mem_range] at hx hy
  have h1 (z : ℕ × ℕ) :
      a z * M + ((f z).1:ℤ) = (z.1:ℤ)-z.2 := by
    change a z * M + ((d z % M).toNat:ℤ) = d z
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hm'.ne'),mul_comm]
    exact Int.mul_ediv_add_emod _ _
  have h2 (z : ℕ × ℕ) :
      b z * N + ((f z).2:ℤ) = (z.2:ℤ)-a z*C := by
    change b z * N + ((e z % N).toNat:ℤ) = e z
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne'),mul_comm]
    exact Int.mul_ediv_add_emod _ _
  have h1x := h1 x
  have h2x := h2 x
  rw [he] at h1x h2x
  have h1y := h1 y
  have h2y := h2 y
  let r := a y - a x
  let t := b y - b x
  have hv : r*C+t*N=(y.2:ℤ)-x.2 := by
    unfold r t
    rw [sub_mul,sub_mul]
    omega
  have hu : r*C+t*N+r*M=(y.1:ℤ)-x.1 := by
    rw [hv]
    unfold r
    rw [sub_mul]
    omega
  refine ⟨r,t,?_,by rw [hv,abs_lt]; omega,by rw [hu,abs_lt]; omega⟩
  by_contra! h
  rw [h.1,h.2,zero_mul,zero_mul,zero_mul] at hu
  rw [h.1,h.2,zero_mul,zero_mul] at hv
  exact hxy (Prod.ext (by omega) (by omega))

theorem box102 {A B W L : ℕ} (hA : 0<A) (hW : 0<W) (hb : 4*W<L^2) :
    ∃ r s : ℤ, (r≠0 ∨ s≠0) ∧ r%2=s%2 ∧
      |r| *(W:ℤ)+(A:ℤ) * |r*B-s*A| < (A:ℤ)*L := by
  have hh : 2*W*(2*A^2)<(A*L)*(A*L) := by
    calc
      _ = 4*W*A^2 := by ring
      _ < L^2*A^2 := Nat.mul_lt_mul_of_pos_right hb (by positivity)
      _ = _ := by ring
  obtain ⟨r,t,hne,hv,hu⟩ := signedSquare102 (by positivity) (by positivity) hh
    ((A:ℤ)*B-(A:ℤ)^2-W)
  push_cast at hv hu
  let s := r-2*t
  have hv' : |(A:ℤ)*(r*B-s*A)-r*W| < (A:ℤ)*L := by
    unfold s
    ring_nf at hv ⊢
    exact hv
  have hu' : |(A:ℤ)*(r*B-s*A)+r*W| < (A:ℤ)*L := by
    unfold s
    ring_nf at hu ⊢
    exact hu
  refine ⟨r,s,by unfold s; omega,by unfold s; omega,?_⟩
  rw [abs_lt] at hv' hu'
  rcases le_total 0 r with h|h
  · rw [abs_of_nonneg h]
    rcases le_total 0 (r*(B:ℤ)-s*A) with hr|hr
    · rw [abs_of_nonneg hr]
      omega
    rw [abs_of_nonpos hr,mul_neg]
    omega
  rw [abs_of_nonpos h,neg_mul]
  rcases le_total 0 (r*(B:ℤ)-s*A) with hr|hr
  · rw [abs_of_nonneg hr]
    omega
  rw [abs_of_nonpos hr,mul_neg]
  omega

end Stage102
