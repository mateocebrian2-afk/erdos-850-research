import Index99
import FlipSmall99

/-! A joint bound on the three bases of the rank-five system, using the
common center divisor. -/
namespace Stage99
open Stage98
set_option maxHeartbeats 1500000

theorem inPowers99 {p M a b c d g : ℕ} (ha : 0<a) (hg : 0<g)
    (ht : 2^g ≡ 1 [MOD M]) (h : p^a*2^b ≡ 1 [MOD M])
    (k : p^c*2^d ≡ 1 [MOD M]) (hc : Nat.Coprime a c) :
    ∃ i : ℕ, i<g ∧ p ≡ 2^i [MOD M] := by
  have cop {z t : ℕ} (hd : z∣t) (he : t ≡ 1 [MOD M]) : z.Coprime M := by
    exact Nat.eq_one_of_dvd_one ((he.dvd_iff (Nat.gcd_dvd_right _ _)).mp
      ((Nat.gcd_dvd_left _ _).trans hd))
  have hp := cop (dvd_mul_of_dvd_left (dvd_pow_self p ha.ne') _) h
  have hq := cop (dvd_pow_self 2 hg.ne') ht
  let P := ZMod.unitOfCoprime p hp
  let Q := ZMod.unitOfCoprime 2 hq
  have ht' : Q^g=1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one]
    simpa only [Q,ZMod.coe_unitOfCoprime,Nat.cast_pow,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht
  have rel (i j : ℕ) (he : p^i*2^j ≡ 1 [MOD M]) : P^i*Q^j=1 := by
    apply Units.ext
    simp only [P,Q,Units.val_mul,Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,Units.val_one]
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  obtain ⟨i,hi,he⟩ := cyclicPower99 P Q hg ht' (rel a b h) (rel c d k) hc
  refine ⟨i,hi,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  simpa only [P,Q,Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,Nat.cast_pow] using
    congrArg (fun z : (ZMod M)ˣ => (z : ZMod M)) he

def orbit99 (G g z : ℕ) := ∃ i : ℕ, i<g ∧ z ≡ 2^i [MOD G]

theorem sharedOrbit99 {X Y A B a b c d u v : ℕ}
    (hA : 1<A) (hB : 1<B) (hA2 : Odd A) (hB2 : Odd B)
    (ha : 0<a) (hc : 0<c) (hu : 0<u) (hv : 0<v)
    (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d)
    (ex : X=2*A^a) (ey : Y=2^(u+1)*A^b) (ex2 : X+2=2^(v+1)*B^c) (ey2 : Y+2=2*B^d)
    (hs : ∀ i : ℕ, i≤2 → same98 (X+i) (Y+i)) :
    let G := Nat.gcd (X+1) (Y+1)
    let g := flipIndex99 a b c d u v
    8≤g ∧ 2^g ≡ 1 [MOD G] ∧ orbit99 G g (A^2) ∧ orbit99 G g B := by
  let G := Nat.gcd (X+1) (Y+1)
  let g := flipIndex99 a b c d u v
  obtain ⟨_,ha',hb',_⟩ := normalSigns99 hA2 hB2 hu hcd ex ey ex2 ey2 hs
  obtain ⟨he,hf⟩ := normalEquations99 ex ey ex2 ey2
  obtain ⟨_,_,hd⟩ := flipOrder99 hA2 hB2 ha' hb' he hf
  have hg : 8≤g := flipEight99 hA hB hA2 hB2 hc hu hv hcd ex ey ex2 ey2 hs
  have hp : 0<g := by omega
  have ht : 2^g ≡ 1 [MOD G] := by
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (show 1≤2^g from pow_pos (by decide : 0<2) g)]
    unfold G
    rw [ex,show Y+1=2*B^d-1 by omega]
    exact hd
  have e0 (z i j : ℕ) (h : G∣z+1) (hz : z=2^i*A^j) :
      (A^2)^j * 2^(i*2) ≡ 1 [MOD G] := by
    rw [←pow_mul,mul_comm 2 j,pow_mul,pow_mul,mul_comm,←mul_pow,←hz]
    apply Nat.ModEq.add_right_cancel' z
    rw [pow_two,show z*z+z=z*(z+1) by ring,add_comm 1]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h _)).trans
      (Nat.modEq_zero_iff_dvd.mpr h).symm
  have e2 (z i j : ℕ) (h : G∣z+1) (hz : z+2=2^i*B^j) :
      B^j * 2^i ≡ 1 [MOD G] := by
    rw [mul_comm,←hz]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr h).add_right 1
  have ht0 : G∣X+1 := Nat.gcd_dvd_left _ _
  have ht1 : G∣Y+1 := Nat.gcd_dvd_right _ _
  exact ⟨hg,ht,inPowers99 ha hp ht (e0 X 1 a ht0 ex) (e0 Y _ _ ht1 ey) hab,
    inPowers99 hc hp ht (e2 X _ _ ht0 ex2) (e2 Y 1 d ht1 ey2) hcd⟩

theorem orbitBound99 {G g A B : ℕ} (hg : 0<g) (ht : 2^g ≡ 1 [MOD G])
    (ha : orbit99 G g (A^2)) (hb : orbit99 G g B)
    {S : Finset ℕ} (hs : ∀ z∈S, z<G ∧ ∃ i j l : ℕ, z=2^i*(A^2)^j*B^l) :
    S.card ≤ g := by
  obtain ⟨a,_,hea⟩ := ha
  obtain ⟨b,_,heb⟩ := hb
  have reduce (e : ℕ) : 2^e ≡ 2^(e%g) [MOD G] := by
    conv_lhs => rw [←Nat.mod_add_div e g,pow_add,pow_mul]
    simpa only [one_pow,mul_one] using (ht.pow (e/g)).mul_left (2^(e%g))
  have sub : S ⊆ (Finset.range g).image (fun i => 2^i%G) := by
    intro z hz
    obtain ⟨hl,i,j,l,he⟩ := hs z hz
    have hc : z ≡ 2^((i+a*j+b*l)%g) [MOD G] := by
      apply Nat.ModEq.trans _ (reduce (i+a*j+b*l))
      rw [he,pow_add,pow_add,pow_mul,pow_mul]
      exact ((hea.pow j).mul_left _).mul (heb.pow l)
    exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (Nat.mod_lt _ hg),
      (show 2^((i+a*j+b*l)%g)%G=z%G from hc.symm).trans (Nat.mod_eq_of_lt hl)⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

end Stage99
