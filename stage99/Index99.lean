import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two multiplicative relations bound the number of products.
The index is the absolute determinant, without a primitivity assumption. -/
namespace Stage99
set_option maxHeartbeats 1500000

def area99 (a b c d : ℕ) := ((a:ℤ)*d-(c:ℤ)*b).natAbs

section
variable {G : Type*} [CommGroup G]

private theorem combine (P Q : G) {a b c d : ℕ}
    (h : P^a*Q^b=1) (k : P^c*Q^d=1) (s t : ℤ) :
    P^((a:ℤ)*s+c*t) * Q^((b:ℤ)*s+d*t) = 1 := by
  rw [zpow_add,zpow_add,mul_mul_mul_comm,zpow_mul,zpow_mul,zpow_mul,zpow_mul,
    zpow_natCast,zpow_natCast,zpow_natCast,zpow_natCast,←mul_zpow,←mul_zpow,h,k,one_zpow,one_zpow,mul_one]

private theorem splitIndex (P Q : G) {a b c d : ℕ} (ha : 0<a)
    (h : P^a*Q^b=1) (k : P^c*Q^d=1) :
    ∃ g r : ℕ, 0<g ∧ g*r=area99 a b c d ∧ Q^r=1 ∧ ∃ e : ℤ, P^g=Q^e := by
  let g := a.gcd c
  have hg : 0<g := Nat.gcd_pos_of_pos_left c ha
  obtain ⟨A,hA⟩ := (show g∣a from Nat.gcd_dvd_left _ _)
  obtain ⟨C,hC⟩ := (show g∣c from Nat.gcd_dvd_right _ _)
  let t : ℤ := A*(d:ℤ)-C*(b:ℤ)
  refine ⟨g,t.natAbs,hg,?_,?_,?_⟩
  · have he : (a:ℤ)*d-(c:ℤ)*b = (g:ℤ)*t := by
      unfold t
      rw [hA,hC,Nat.cast_mul,Nat.cast_mul]
      ring
    rw [area99,he,Int.natAbs_mul,Int.natAbs_natCast]

  · have he := combine P Q h k (-(C:ℤ)) A
    have hz : (a:ℤ)*(-C)+c*A=0 := by
      rw [hA,hC,Nat.cast_mul,Nat.cast_mul]
      ring
    rw [hz,zpow_zero,one_mul,show (b:ℤ)*(-C)+d*A=t by unfold t; ring] at he
    rw [←zpow_natCast,Int.natCast_natAbs]
    rcases le_total 0 t with hp|hn
    · rwa [abs_of_nonneg hp]
    rw [abs_of_nonpos hn,zpow_neg,he,inv_one]
  · have he := combine P Q h k (a.gcdA c) (a.gcdB c)
    rw [←Nat.gcd_eq_gcd_ab,zpow_natCast] at he
    refine ⟨-((b:ℤ)*a.gcdA c+d*a.gcdB c),?_⟩
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left he

private theorem reducePow (Q : G) {r : ℕ} (hr : 0<r) (hq : Q^r=1) (e : ℤ) :
    ∃ j : ℕ, j<r ∧ Q^e=Q^j := by
  have hp : (0:ℤ)<r := by omega
  have hl := Int.emod_lt_of_pos e hp
  have hn := Int.emod_nonneg e hp.ne'
  refine ⟨(e%r).toNat,by omega,?_⟩
  rw [←zpow_natCast,Int.toNat_of_nonneg hn]
  conv_lhs => rw [←Int.emod_add_mul_ediv e (r:ℤ),zpow_add,zpow_mul,zpow_natCast,hq,one_zpow,mul_one]

theorem indexCover99 (P Q : G) {a b c d : ℕ} (ha : 0<a)
    (h : P^a*Q^b=1) (k : P^c*Q^d=1) (hp : 0<area99 a b c d) :
    ∃ S : Finset G, S.card≤area99 a b c d ∧ ∀ i j : ℕ, P^i*Q^j∈S := by
  classical
  obtain ⟨g,r,hg,he,hq,e,hpe⟩ := splitIndex P Q ha h k
  have hr : 0<r := Nat.pos_of_mul_pos_left (he.symm ▸ hp : 0<g*r)
  let f := fun z : ℕ × ℕ => P^z.1*Q^z.2
  refine ⟨((Finset.range g ×ˢ Finset.range r).image f),?_,?_⟩
  · apply Finset.card_image_le.trans
    rw [Finset.card_product,Finset.card_range,Finset.card_range,he]
  intro i j
  obtain ⟨l,hl,hh⟩ := reducePow Q hr hq (e*(i/g:ℕ)+j)
  apply Finset.mem_image.mpr
  refine ⟨(i%g,l),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt i hg),
      Finset.mem_range.mpr hl⟩,?_⟩
  change P^(i%g)*Q^l=P^i*Q^j
  rw [←hh,zpow_add,zpow_mul,zpow_natCast,zpow_natCast,←hpe,←pow_mul,←mul_assoc,
      ←pow_add,Nat.mod_add_div]

theorem cyclicPower99 (P Q : G) {a b c d g : ℕ} (hg : 0<g) (hq : Q^g=1)
    (h : P^a*Q^b=1) (k : P^c*Q^d=1) (hc : Nat.Coprime a c) :
    ∃ i : ℕ, i<g ∧ P=Q^i := by
  have he := combine P Q h k (a.gcdA c) (a.gcdB c)
  rw [←Nat.gcd_eq_gcd_ab,hc.gcd_eq_one,zpow_natCast,pow_one] at he
  obtain ⟨i,hi,hl⟩ := reducePow Q hg hq (-((b:ℤ)*a.gcdA c+d*a.gcdB c))
  refine ⟨i,hi,?_⟩
  rw [←hl,zpow_neg]
  exact eq_inv_of_mul_eq_one_left he

end

theorem indexBound99 {p q M a b c d : ℕ} (ha : 0<a)
    (hp : Nat.Coprime p M) (hq : Nat.Coprime q M)
    (h : p^a*q^b ≡ 1 [MOD M]) (k : p^c*q^d ≡ 1 [MOD M])
    (hd : 0<area99 a b c d)
    {S : Finset ℕ} (hs : ∀ z∈S, z<M ∧ ∃ i j : ℕ, z=p^i*q^j) :
    S.card≤area99 a b c d := by
  let P := ZMod.unitOfCoprime p hp
  let Q := ZMod.unitOfCoprime q hq
  have lift (i j : ℕ) : ↑(P^i*Q^j) = (↑(p^i*q^j) : ZMod M) := by
    simp only [P,Q,Units.val_mul,Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,
      Nat.cast_mul,Nat.cast_pow]
  have trivialize (i j : ℕ) (hh : p^i*q^j ≡ 1 [MOD M]) : P^i*Q^j=1 := by
    apply Units.ext
    rw [lift,(ZMod.natCast_eq_natCast_iff _ _ _).mpr hh,Nat.cast_one,Units.val_one]
  obtain ⟨T,ht,hT⟩ := indexCover99 P Q ha (trivialize _ _ h) (trivialize _ _ k) hd
  classical
  let f : ℕ → ZMod M := fun z => ↑z
  let t : (ZMod M)ˣ → ZMod M := fun u => ↑u
  have hi : Set.InjOn f (↑S : Set ℕ) := by
    intro x hx y hy he
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp he).eq_of_lt_of_lt (hs x hx).1 (hs y hy).1
  have hsub : S.image f ⊆ T.image t := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_,i,j,rfl⟩ := hs u hu
    exact Finset.mem_image.mpr ⟨_,hT i j,lift i j⟩
  rw [←Finset.card_image_iff.mpr hi]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ht)

end Stage99
