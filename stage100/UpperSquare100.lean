import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-! A finite square packing proof of the optimized approximation bound.
The first coordinate records u+v modulo 2W. The second undoes the shift
along this direction before taking the residue modulo M. -/
namespace Stage100
set_option maxHeartbeats 1500000

private theorem squarePacking {W M H C : ℕ} (hw : 0<W) (hh : H≤M)
    (hbig : 2*W*M < H*H) :
    ∃ r q : ℕ, 0<r ∧ r*W + r*C < q*M + H ∧ r*W + q*M < r*C + H := by
  let T := Finset.range H ×ˢ Finset.range H
  let S := Finset.range (2*W) ×ˢ Finset.range M
  have hc : S.card<T.card := by
    simpa only [S,T,Finset.card_product,Finset.card_range] using hbig
  have hm : 0<M := by
    by_contra! h
    rw [show H=0 by omega,mul_zero] at hbig
    omega
  have hw' : 0<2*W := by omega
  let a (z : ℕ × ℕ) := (z.1+z.2)/(2*W)
  let d (z : ℕ × ℕ) := z.1 + (H-a z*W) + a z*C
  let b (z : ℕ × ℕ) := d z / M
  let f (z : ℕ × ℕ) := ((z.1+z.2)%(2*W),d z % M)
  have hf : Set.MapsTo f T S := by
    intro z _
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hw'),
      Finset.mem_range.mpr (Nat.mod_lt _ hm)⟩
  obtain ⟨x,hx,y,hy,hxy,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hf
  obtain ⟨x,hx,y,hy,hxy,he,ha⟩ :
      ∃ x ∈ T, ∃ y ∈ T, x≠y ∧ f x=f y ∧ a x≤a y := by
    rcases le_total (a x) (a y) with h|h
    · exact ⟨x,hx,y,hy,hxy,he,h⟩
    exact ⟨y,hy,x,hx,hxy.symm,he.symm,h⟩
  simp only [T,Finset.mem_product,Finset.mem_range] at hx hy
  have hsum (z : ℕ × ℕ) : 2*(a z*W) + (f z).1 = z.1+z.2 := by
    rw [←mul_assoc,mul_comm 2 (a z),mul_assoc]
    exact Nat.div_add_mod' _ _
  have hdiff (z : ℕ × ℕ) : b z*M+(f z).2 = z.1 + (H-a z*W) + a z*C := by
    rw [mul_comm]
    exact Nat.div_add_mod _ _
  have hu := hsum x
  have hv := hdiff x
  rw [he] at hu hv
  have hu' := hsum y
  have hv' := hdiff y
  let r := a y-a x
  have hrw : r*W+a x*W=a y*W := by
    rw [←add_mul,Nat.sub_add_cancel ha]
  have hrc : r*C+a x*C=a y*C := by
    rw [←add_mul,Nat.sub_add_cancel ha]
  have hb : b x≤b y := by
    by_contra! h
    have := Nat.mul_le_mul_right M (show b y+1≤b x by omega)
    rw [add_mul,one_mul] at this
    omega
  let q := b y-b x
  have hqm : q*M+b x*M=b y*M := by
    rw [←add_mul,Nat.sub_add_cancel hb]
  have h1 : y.1 + r*C = x.1+r*W+q*M := by omega
  have h2 : y.2 + q*M = x.2+r*W+r*C := by omega
  have hr : 0<r := by
    by_contra! h
    rw [show r=0 by omega,zero_mul,zero_mul] at h1 h2
    have hq : q=0 := by
      by_contra! hq
      have := Nat.le_mul_of_pos_left M (Nat.pos_of_ne_zero hq)
      omega
    rw [hq,zero_mul] at h1 h2
    exact hxy (Prod.ext (by omega) (by omega))
  exact ⟨r,q,hr,by omega,by omega⟩

/-- A square with side A*L cannot contain more than 2W*h*A² points. -/
theorem optimizeSquare100 {h A B L W : ℕ} (ha : 0<A) (hab : A≤B) (hl : 0<L)
    (hmax : L≤h*A) (hh : ∀ r q e : ℕ, 0<r →
      r*B≤(r+h*q)*A+e → (r+h*q)*A≤r*B+e → A*L≤r*W+e*A) :
    L^2≤2*h*W := by
  have hw : 0<W := by
    have he : (h*A+h*(B-A))*A=h*A*B := by
      rw [←mul_add,Nat.add_sub_of_le hab]; ring
    have := hh (h*A) (B-A) 0 (hl.trans_le hmax) (by omega) (by omega)
    rw [zero_mul,add_zero] at this
    exact Nat.pos_of_mul_pos_left ((Nat.mul_pos ha hl).trans_le this)
  by_contra! hbig
  have ht : A*L ≤ h*A*A := by
    rw [mul_comm A L]
    exact Nat.mul_le_mul_right _ hmax
  have hbig' : 2*W*(h*A*A)<A*L*(A*L) := by
    calc
      _ = 2*h*W*(A*A) := by ring
      _ < L^2*(A*A) := Nat.mul_lt_mul_of_pos_right hbig (Nat.mul_pos ha ha)
      _ = _ := by ring
  obtain ⟨r,q,hr,hu,hv⟩ := squarePacking (C:=(B-A)*A) hw ht hbig'
  have he : r*((B-A)*A)+r*A*A=r*B*A := by
    rw [←mul_assoc,←add_mul,←mul_add,Nat.sub_add_cancel hab]
  have hf : q*(h*A*A)+r*A*A=(r+h*q)*A*A := by ring
  rcases le_total (r*B) ((r+h*q)*A) with hle|hle
  · have := hh r q ((r+h*q)*A-r*B) hr (by omega) (by omega)
    rw [Nat.sub_mul,mul_assoc r B A] at this
    rw [mul_assoc r B A] at he
    omega
  have := hh r q (r*B-(r+h*q)*A) hr (by omega) (by omega)
  rw [Nat.sub_mul] at this
  omega

end Stage100
