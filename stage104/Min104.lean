import All104
import Mathlib.Data.Finset.Max

/-! A single occurrence realizes the least ratio across the entire block. -/
namespace Stage104
open Stage98
set_option maxHeartbeats 1200000

theorem min104 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) :
    ∃ j q : ℕ, j≤2 ∧ q.Prime ∧ q∣x+j ∧ ∀ i p : ℕ, i≤2 → p.Prime → p∣x+i →
      (y+j).factorization q * (x+i).factorization p ≤
        (x+j).factorization q * (y+i).factorization p := by
  let S := (Finset.range 3 ×ˢ Finset.range (x+3)).filter
    (fun u : ℕ × ℕ => u.2.Prime ∧ u.2∣x+u.1)
  let f (u : ℕ × ℕ) := ((y+u.1).factorization u.2 : ℚ) / (x+u.1).factorization u.2
  have mem {i p : ℕ} (hi : i≤2) (hp : p.Prime) (hd : p∣x+i) : (i,p)∈S := by
    have := Nat.le_of_dvd (by omega : 0<x+i) hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by change i<3; omega),Finset.mem_range.mpr
        (by change p<x+3; omega)⟩,hp,hd⟩
  have hS : S.Nonempty := by
    obtain ⟨p,_,hp,_,_,hp',_⟩ := twoPrimes98 hx hxy hs (by decide : 0≤2)
    exact ⟨_,mem (by decide : 0≤2) hp hp'⟩
  obtain ⟨⟨j,q⟩,hq,hm⟩ := Finset.exists_min_image S f hS
  obtain ⟨hw,hq',hd⟩ := Finset.mem_filter.mp hq
  have hj : j<3 := Finset.mem_range.mp (Finset.mem_product.mp hw).1
  change q.Prime at hq'
  change q∣x+j at hd
  refine ⟨j,q,by omega,hq',hd,?_⟩
  intro i p hi hp hp'
  have ha : 0<((x+j).factorization q : ℚ) := by
    exact_mod_cast hq'.factorization_pos_of_dvd (by omega) hd
  have hb : 0<((x+i).factorization p : ℚ) := by
    exact_mod_cast hp.factorization_pos_of_dvd (by omega) hp'
  have hl := (div_le_div_iff₀ ha hb).mp (hm (i,p) (mem hi hp hp'))
  rw [mul_comm ((x+j).factorization q)]
  exact_mod_cast hl

end Stage104
