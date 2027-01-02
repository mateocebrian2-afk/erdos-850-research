import ShapeSmallK108
import CongruenceSmallK108

/-! A square divisibility at the center forces full rank whenever 9 does not divide K. -/
namespace Stage108
open Stage95 Stage98 Stage106 Stage107
set_option maxHeartbeats 1700000

theorem fullSmallK108 {x y t J K : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hd : tail95 x y 1=1)
    (ht : 2*(y-x)=t*block95 x) (hred : reduced107 t J K)
    (h9 : ¬9∣K) (hX : (x+1)^2∣y+1) :
    freeSix107 (y/x) ((y+2)/(x+2)) (t+1) ((y+1)/(x+1)) K J := by
  by_contra hn
  obtain ⟨B,hb,hB,he,_⟩ := central107 hx hxy hs ((denominator106 hx hxy).mp hd) ht
  obtain ⟨s,hs',hsb⟩ : ∃ s : ℕ, (s=1 ∨ s=2) ∧ s*B+K=(K+s)*(x+1)^2 := by
    rcases hred with ⟨h,h'⟩|⟨_,h,h'⟩
    · rw [h,h'] at he
      exact ⟨1,Or.inl rfl,by linarith only [he]⟩
    rw [h,h'] at he
    exact ⟨2,Or.inr rfl,by omega⟩
  have hXB : x+1∣B := by
    rw [hB,pow_two] at hX
    exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0<x+1) hX
  have hXK : x+1∣K := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_right hXB s)).mp
    rw [hsb]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  obtain ⟨_,q,_,_,_,_,_,hq,_⟩ := noLoss106 hx hxy hs hd
  have hv := hq.2.2
  rw [hB,Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply] at hv
  have ha := hq.1.factorization_pos_of_dvd (by omega : x+1≠0) hq.2.1
  have hqk : q^2∣K := by
    have hqb := (hq.1.pow_dvd_iff_le_factorization (by omega : B≠0)).mpr
      (show 2≤B.factorization q by omega)
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_right hqb s)).mp
    rw [hsb]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hq.2.1 2) _
  have hq3 : q≠3 := by rintro rfl;exact h9 hqk
  have hw := shapeSmallK108 (by omega : 0<x+1) (by omega : 0<K) h9 hXK
    (fun p hp hpk hp3 => (threshold107 hx hxy hs hd ht hred hn hq hq3 hp hpk hp3).1)
  obtain ⟨u,v,hu,hv',hr⟩ : ∃ u v : ℕ, (u=1 ∨ u=3) ∧ (v=1 ∨ v=3) ∧ u*K=v*(x+1)^2 := by
    rcases hw with h|h|h
    · exact ⟨1,1,Or.inl rfl,Or.inl rfl,by omega⟩
    · exact ⟨1,3,Or.inl rfl,Or.inr rfl,by omega⟩
    exact ⟨3,1,Or.inr rfl,Or.inl rfl,by omega⟩
  have heq := smallCompareSmallK108 hq.1 hs' hu hv'
    (congruenceSmallK108 (by omega : 0<B) hB hq hqk hsb hr)
  have heq' : K=s*(x+1)^2 := by
    apply Nat.mul_left_cancel (show 0<u by omega)
    rw [hr,heq,mul_assoc]
  have hpow : B=(x+1)^4 := by
    apply Nat.mul_left_cancel (show 0<s by omega)
    rw [heq'] at hsb
    linarith only [hsb]
  apply rankTwo98 hx hxy hs (by decide : 1≤2) (by decide : 0<5) (by decide : 0<1)
  rw [pow_one,hB,hpow]
  ring

end Stage108
