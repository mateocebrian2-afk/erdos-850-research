import Potential98

/-! A rejection test by inequalities on a single table. -/
namespace Stage98
open Stage95
set_option maxHeartbeats 1500000

def blocks98 (y F k : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, 0<c → c≤k → F*c<y → ∃ i : ℕ, i≤2 ∧ y+i-F*c < w (y+i-F*c)

private theorem representative {k : ℕ} (hk : 0<k) (d : ℕ) :
    ∃ c : ℕ, 0<c ∧ c≤k ∧ d ≡ c [MOD k] := by
  by_cases h : d%k=0
  · exact ⟨k,hk,le_rfl,show d%k=k%k by rw [h,Nat.mod_self]⟩
  exact ⟨d%k,by omega,(Nat.mod_lt d hk).le,(Nat.mod_mod d k).symm⟩

private theorem covers {y F i : ℕ} (hy : 0<y) (hr : upperRad95 y∣F)
    (hi : i≤2) {a : ℕ} (ha : supported98 (y+i) a) : supported98 F a := by
  refine ⟨ha.1,?_⟩
  intro p hp hd
  have hh := ha.2 p hp hd
  have hd' : p∣y*(y+1)*(y+2) := by
    interval_cases i
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hh _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh _) _
    exact dvd_mul_of_dvd_right hh _
  apply dvd_trans _ hr
  exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp,hd',by positivity⟩)

theorem blocksReject98 {y F k : ℕ} {w : ℕ → ℕ} (hy : 0<y) (hf : 0<F) (hk : 0<k)
    (hr : upperRad95 y∣F) (hw : potential98 F (F*k) w)
    (hb : blocks98 y F k w) : ¬joint98 y F k := by
  rintro ⟨d,hd⟩
  obtain ⟨c,hc,hck,he⟩ := representative hk d
  have hh (i : ℕ) (hi : i≤2) : F*c<y+i ∧ w (y+i-F*c)≤y+i-F*c := by
    obtain ⟨u,hu,hu'⟩ := hd i hi
    have hl := hu'.trans he
    have hy' : 0<y+i := by omega
    rw [memFibre98 hy' hf, localEntry98 hy' hf] at hu
    obtain ⟨hpos,hlt,hs⟩ := hu
    have hv := Nat.mul_le_mul_left F (hl.symm.le_of_lt_add (by omega))
    have hm := Nat.ModEq.sub hlt.le (hv.trans hlt.le) (Nat.ModEq.refl (y+i)) (hl.mul_left' F)
    rw [←hw.2.1 _ _ hm]
    exact ⟨by omega,(potentialLe98 hw (covers hy hr hi hs)).trans (by omega)⟩
  obtain ⟨i,hi,hl⟩ := hb c hc hck (hh 0 (by decide)).1
  exact (not_lt_of_ge (hh i hi).2) hl

theorem canonicalBlocks98 {y F k : ℕ} (hy : 0<y) (hf : 0<F)
    (hj : ¬joint98 y F k) : blocks98 y F k (cost98 F (F*k) (y+3)) := by
  intro c hc _ hlt
  by_contra! hno
  apply hj
  refine ⟨c,?_⟩
  intro i hi
  obtain ⟨a,hs,he,ha⟩ := costWitness98 (by omega : y+i-F*c<y+3) (hno i hi)
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' ha).mp he
  let u := c+k*t
  have hg : a+F*u=y+i := by
    unfold u
    rw [mul_add,←mul_assoc F k]
    omega
  have hdiv : k∣u-c := by rw [show u-c=k*t by unfold u; omega]; exact dvd_mul_right _ _
  refine ⟨u,?_,((Nat.modEq_iff_dvd' (show c≤u by unfold u; omega)).mpr hdiv).symm⟩
  have hb : 0<y+i := by omega
  have := hs.1
  rw [memFibre98 hb hf, localEntry98 hb hf, show y+i-F*u=a by omega]
  refine ⟨by unfold u; omega,by omega,hs.1,?_⟩
  intro p hp hd
  rw [←hg]
  exact dvd_add hd (dvd_mul_of_dvd_left (hs.2 p hp hd) _)

theorem dual98 {y F k : ℕ} (hy : 0<y) (hf : 0<F) (hk : 0<k)
    (hr : upperRad95 y∣F) :
    ¬joint98 y F k ↔ ∃ w, potential98 F (F*k) w ∧ blocks98 y F k w := by
  constructor
  · intro hn
    exact ⟨_,costPotential98 _ _ _,canonicalBlocks98 hy hf hn⟩
  rintro ⟨w,hw,hb⟩
  exact blocksReject98 hy hf hk hr hw hb

theorem certificateEscape98 {y k : ℕ} {w : ℕ → ℕ} (hk : 0<k)
    (hw : potential98 (upperRad95 y) (upperRad95 y*k) w)
    (hb : blocks98 y (upperRad95 y) k w)
    {x m : ℕ} (hx : 0<x) (hxy : x<y) (hm : y-x=m*upperRad95 y) :
    ∃ p : ℕ, p.Prime ∧ p∣tail95 x y 1 ∧ ¬p∣m*upperRad95 y :=
  jointEscape98 (blocksReject98 (hx.trans hxy) (radPos98 (hx.trans hxy)) hk
    (dvd_refl _) hw hb) hx hxy hm

theorem certificateIff98 {y n : ℕ} (hy : 0<y) (hn : 0<n) :
    (¬∃ x, match98 x y) ↔
      ∃ k, primePower98 k ∧ k^n≤constant98 n*(y+2) ∧
        ∃ w, potential98 (upperRad95 y) (upperRad95 y*k) w ∧ blocks98 y (upperRad95 y) k w := by
  have hp {k : ℕ} (h : primePower98 k) : 0<k := by
    obtain ⟨p,a,hp,_,rfl⟩ := h
    exact pow_pos hp.pos _
  constructor
  · intro h
    obtain ⟨k,hk,hb,_,he⟩ := upperExact98 hy hn
    exact ⟨k,hk,hb,(dual98 hy (radPos98 hy) (hp hk) (dvd_refl _)).mp (mt he.mpr h)⟩
  rintro ⟨k,hk,_,hw⟩ h
  obtain ⟨u,hu⟩ := (commonIff98 hy).mp h
  exact (dual98 hy (radPos98 hy) (hp hk) (dvd_refl _)).mpr hw
    ⟨u,fun i hi => ⟨u,hu i hi,Nat.ModEq.refl _⟩⟩

end Stage98
