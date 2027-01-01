import Heavy86
import Bezout86
namespace Stage86
open Finset MvPolynomial
set_option maxHeartbeats 1500000
variable {F ι : Type} [Field F] [Fintype ι]

theorem common86 {K : ℕ} (z : ι → Fin 2 → F)
    (hinj : Function.Injective z) (hz : ∃ t, z t = 0)
    (hc : K^2 < Fintype.card ι)
    {f : MvPolynomial (Fin 2) F} (hf : f ≠ 0) (hd : f.totalDegree < K)
    (hv : ∀ i j, eval (z i + z j) f = 0) :
    ∃ g : MvPolynomial (Fin 2) F, Irreducible g ∧ g.totalDegree < K ∧
      (∃ x, eval x g = 0) ∧ ∀ i, g ∣ shift86 (z i) f := by
  classical
  obtain ⟨t,ht⟩ := hz
  have he (i : ι) (_hi : i ∈ univ) : eval (z i) f = 0 := by
    simpa [ht] using hv i t
  have hh : K*f.totalDegree < 1*(univ : Finset ι).card := by
    rw [one_mul,card_univ]
    exact (Nat.mul_le_mul_left K hd.le).trans_lt (by simpa [sq] using hc)
  obtain ⟨g,U,hg,hdeg,_,hU,hsize⟩ := heavy86 (fun i a => eval (z i) a = 0)
    (fun i a h => (h.map (eval (z i))).ne_zero)
    (fun i a b h => mul_eq_zero.mp (by rw [← map_mul];exact h)) K 1 hf univ he hh
  rw [one_mul] at hsize
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0<U.card)
  refine ⟨g,hg,hdeg.trans_lt hd,⟨z i,hU i hi⟩,?_⟩
  intro j
  by_contra hn
  have hb := bezout86 hg hn (U.image z) (by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    exact ⟨hU r hr,by rw [evalShift86];exact hv r j⟩)
  rw [card_image_of_injective _ hinj] at hb
  exact hsize.not_ge (hb.trans (by rw [mul_comm K]; exact Nat.mul_le_mul_left _ ((degreeShift86 _ _).trans hd.le)))

theorem many86 {K : ℕ} (z : ι → Fin 2 → F)
    (hc : K^2 < Fintype.card ι)
    {f g : MvPolynomial (Fin 2) F} (hf : f ≠ 0) (hd : f.totalDegree < K)
    (hg : Irreducible g) (ht : ∀ i, g ∣ shift86 (z i) f) :
    ∃ S : Finset ι, Fintype.card ι < K*S.card ∧
      ∀ i ∈ S, ∀ j ∈ S, ∀ x, eval x g = 0 → eval (x+(z i-z j)) g = 0 := by
  classical
  have hh : Fintype.card ι*f.totalDegree < K*(univ : Finset ι).card := by
    rw [card_univ, mul_comm K]
    exact Nat.mul_lt_mul_of_pos_left hd (by omega)
  obtain ⟨q,S,hq,_,_,hS,hsize⟩ := heavy86 (fun i a => g ∣ shift86 (z i) a)
    (fun i a h hh => hg.not_isUnit (isUnit_of_dvd_unit hh (h.map _)))
    (fun i a b h => hg.prime.dvd_or_dvd (by rw [← map_mul];exact h))
    _ _ hf univ (fun i _ => ht i) hh
  have hpos := irrPos86 hq
  refine ⟨S, (Nat.le_mul_of_pos_right _ hpos).trans_lt hsize,?_⟩
  intro i hi j hj x hx
  have hqj := (hg.associated_of_dvd (irrShift86 (z j) hq) (hS j hj)).symm.dvd
  have he : eval x (shift86 (z i) q)=0 := by
    obtain ⟨r,hr⟩ := hS i hi
    rw [hr,map_mul,hx,zero_mul]
  rw [evalShift86] at he
  obtain ⟨r,hr⟩ := hqj
  rw [hr,map_mul,evalShift86,show x+(z i-z j)+z j=x+z i by abel,he,zero_mul]

end Stage86
