import GapRank98
import SmallBase100
import Index99

/-! A common 2,3-smooth part of the neighbors divides a valuation
determinant times a fixed low-degree polynomial in either base. -/
namespace Stage102
open Stage99 Stage100
set_option maxHeartbeats 1500000

private theorem toArea102 {M P j k : ℕ} (hp : 0<P) (hM : M.Coprime P)
    (h : P^j ≡ P^k [MOD M]) :
    M ∣ P^((j:ℤ)-k).natAbs-1 := by
  have aux {a b : ℕ} (hle : a≤b) (he : P^a ≡ P^b [MOD M]) :
      M ∣ P^(b-a)-1 := by
    apply (Nat.modEq_iff_dvd' (show 1≤P^(b-a) by exact Nat.pow_pos hp)).mp
    apply Nat.ModEq.cancel_left_of_coprime (hM.pow_right a).gcd_eq_one
    rwa [mul_one,←pow_add,Nat.add_sub_of_le hle]
  rcases le_total j k with hj|hj
  · rw [show ((j:ℤ)-k).natAbs=k-j by omega]
    exact aux hj h
  rw [show ((j:ℤ)-k).natAbs=j-k by omega]
  exact aux hj h.symm

theorem areaMod102 {P Q M a b c d : ℕ} (hp : 1<P) (hM : M.Coprime P)
    (hx : (P^a*Q^b)^2 ≡ 1 [MOD M]) (hy : (P^c*Q^d)^2 ≡ 1 [MOD M]) :
    M ∣ (P^2)^area99 a b c d-1 := by
  rw [show area99 a b c d = ((↑(a*d:ℕ):ℤ)-↑(c*b:ℕ)).natAbs by simp [area99]]
  apply toArea102 (by positivity) (hM.pow_right 2)
  have he := (hy.pow b).mul_left ((P^2)^(a*d))
  have hf := (hx.pow d).mul_left ((P^2)^(c*b))
  rw [one_pow,mul_one] at he hf
  have h1 : (P^2)^(a*d)*((P^c*Q^d)^2)^b=(P^2)^(c*b)*((P^a*Q^b)^2)^d := by
    simp only [mul_pow,←pow_mul]
    rw [show c*2*b=2*(c*b) by ring, show a*2*d=2*(a*d) by ring,
      show d*2*b=b*2*d by ring,mul_left_comm]
  exact he.symm.trans (h1.symm ▸ hf)

theorem smoothLte102 {P D i j : ℕ} (hp : 1<P) (hD : 0<D)
    (h : 2^i*3^j ∣ (P^2)^D-1) : 2^i*3^j ∣ (P^2-1)*D := by
  have hp2 := Nat.one_lt_pow (by decide : 2≠0) hp
  have hx := Nat.one_lt_pow hD.ne' hp2
  have hp3 : 0<P^2-1 := by omega
  have hnot {p : ℕ} (ht : p.Prime) (hd : p∣(P^2)^D-1) : ¬ p∣P := by
    intro he
    have hh := dvd_pow (dvd_pow he (by decide : 2≠0)) hD.ne'
    exact ht.not_dvd_one ((Nat.dvd_sub_iff_right hx.le hh).mp hd)
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (((by decide : Nat.Coprime 2 3).pow_left i).pow_right j)
  · by_cases hi : i=0
    · simp [hi]
    have h2 := (dvd_mul_right (2^i) (3^j)).trans h
    have hP := hnot Nat.prime_two ((dvd_pow_self _ hi).trans h2)
    have h4 : P^2%4=1 := by
      rw [Nat.pow_mod]
      rcases (show P%4=1 ∨ P%4=3 by omega) with hh|hh <;> rw [hh]
    have hh := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h2
    rw [valMinus100 hp2 h4 hD] at hh
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr
    rwa [Nat.factorization_mul hp3.ne' hD.ne',Finsupp.add_apply]
  by_cases hj : j=0
  · simp [hj]
  have h3 := (dvd_mul_left (3^j) (2^i)).trans h
  have hP := hnot Nat.prime_three ((dvd_pow_self _ hj).trans h3)
  have he : 3∣P^2-1 := by
    have hb : P^2%3=1 := by
      rw [Nat.pow_mod]
      rcases (show P%3=1 ∨ P%3=2 by omega) with hh|hh <;> rw [hh]
    omega
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ht := padicValNat.pow_sub_pow (by decide : Odd 3) hp2 he
    (fun h => hP (Nat.prime_three.dvd_of_dvd_pow h)) hD.ne'
  rw [one_pow,←Nat.factorization_def _ Nat.prime_three,
    ←Nat.factorization_def _ Nat.prime_three,←Nat.factorization_def _ Nat.prime_three] at ht
  have hh := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp h3
  apply (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mpr
  rwa [Nat.factorization_mul hp3.ne' hD.ne',Finsupp.add_apply,←ht]

theorem cofactorLift102 {P W M D : ℕ} (hp : 1<P) (h : M∣(P^2-1)*D) :
    W*D ≡ (P*W)*P*D [MOD M] := by
  have ha : 1≤P^2 := Nat.pow_pos (by omega)
  have he : D ≡ P^2*D [MOD M] := by
    have hh := Nat.mul_le_mul_right D ha
    rw [one_mul] at hh
    apply (Nat.modEq_iff_dvd' hh).mpr
    rwa [Nat.sub_mul,one_mul] at h
  have hb := he.mul_left W
  rwa [show W*(P^2*D)=P*W*P*D by ring] at hb

theorem cubeTransfer102 {P W M D : ℕ} (hp : 1<P) (hw : P<W)
    (hD : 0<D) (h : M∣(P^2-1)*D)
    (hu : P*W ≡ 1 [MOD M] ∨ M∣P*W+1) :
    M^3 < 4*(P*W)^2*D^3 := by
  have he := cofactorLift102 (W:=W) hp h
  have hk : M≤(W+P)*D := by
    rcases hu with hs|hs
    · have hh := he.trans ((hs.mul_right P).mul_right D)
      rw [one_mul] at hh
      have hl := Nat.mul_lt_mul_of_pos_right hw hD
      have hm := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hl.le).mp hh.symm)
      rw [add_mul]
      omega
    have hh := he.add_right (P*D)
    rw [show P*W*P*D+P*D=(P*W+1)*P*D by ring,←add_mul] at hh
    have hh' := hh.trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hs P) D).modEq_zero_nat
    exact Nat.le_of_dvd (by positivity) (Nat.modEq_zero_iff_dvd.mp hh')
  have hp2 := Nat.one_lt_pow (by decide : 2≠0) hp
  have hl := (Nat.le_of_dvd (Nat.mul_pos (by omega) hD) h).trans_lt
    (Nat.mul_lt_mul_of_pos_right (by omega : P^2-1<P^2) hD)
  have ht := hk.trans (Nat.mul_le_mul_right D (by omega : W+P≤2*W))
  have hw0 : 0<W := by omega
  calc
    M^3 = M*M^2 := by ring
    _ < (P^2*D)*(2*W*D)^2 :=
      Nat.mul_lt_mul_of_lt_of_le hl (Nat.pow_le_pow_left ht 2) (by positivity)
    _ = _ := by ring

/-- At the right endpoint, the cofactor is subtracted, so the small
base itself is below the determinant if the lower center divides the upper. -/
theorem rightTransfer102 {P W X D : ℕ} (hp : 1<P) (hw : P<W)
    (hD : 0<D) (h : X∣(P^2-1)*D) (hu : P*W=X+1) :
    P<D ∧ X<D^3 := by
  have he := cofactorLift102 (W:=W) hp h
  have hs : P*W ≡ 1 [MOD X] := by
    rw [hu]
    simpa only [zero_add] using (dvd_refl X).modEq_zero_nat.add_right 1
  have hh := he.trans ((hs.mul_right P).mul_right D)
  rw [one_mul] at hh
  have hl := Nat.mul_lt_mul_of_pos_right hw hD
  have hm := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hl.le).mp hh.symm)
  have hpd : P<D := by
    by_contra! hle
    have ht := Nat.mul_le_mul_right W hle
    rw [mul_comm D W,hu] at ht
    have := Nat.le_mul_of_pos_right P hD
    omega
  have hp2 := Nat.one_lt_pow (by decide : 2≠0) hp
  refine ⟨hpd,?_⟩
  have hbound := Nat.le_of_dvd (Nat.mul_pos (by omega) hD) h
  have hi := Nat.pow_lt_pow_left hpd (by decide : 2≠0)
  rw [pow_succ D 2]
  exact hbound.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) hD)

private theorem cofactor102 {P Q a b : ℕ} (hp : 1<P) (hPQ : P<Q) (ha : 0<a) (hb : 0<b) :
    ∃ W : ℕ, P<W ∧ P^a*Q^b=P*W := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  refine ⟨P^l*Q^b,?_,by rw [pow_succ',mul_assoc]⟩
  exact hPQ.trans_le ((Nat.le_self_pow hb.ne' Q).trans
    (Nat.le_mul_of_pos_left _ (by positivity)))

theorem smoothDet102 {P Q a b c d i j : ℕ}
    (hp : 1<P) (ha : 0<a) (hd : 0<area99 a b c d)
    (hx : (P^a*Q^b)^2 ≡ 1 [MOD 2^i*3^j])
    (hy : (P^c*Q^d)^2 ≡ 1 [MOD 2^i*3^j]) :
    2^i*3^j ∣ (P^2-1)*area99 a b c d := by
  have hm : (2^i*3^j).Coprime P := by
    apply Nat.coprime_of_dvd
    intro l hl hlm hlp
    have hh := hx.of_dvd hlm
    have h1 := dvd_mul_of_dvd_left (dvd_pow hlp ha.ne') (Q^b)
    exact hl.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (hh.symm.trans
      (dvd_pow h1 (by decide : 2≠0)).modEq_zero_nat))
  exact smoothLte102 hp hd (areaMod102 hp hm hx hy)

private theorem signs102 {M U : ℕ} (h : U ≡ 1 [MOD M] ∨ M∣U+1) :
    U^2 ≡ 1 [MOD M] := by
  rcases h with h|h
  · simpa only [one_pow] using h.pow 2
  have hh := h.modEq_zero_nat.mul_right U
  rw [zero_mul,add_mul,one_mul] at hh
  have hl := h.modEq_zero_nat
  rw [add_comm U 1] at hl
  rw [pow_two]
  exact Nat.ModEq.add_right_cancel' U (hh.trans hl.symm)

theorem smoothCube102 {P Q a b c d i j : ℕ} (hp : 1<P) (hPQ : P<Q)
    (ha : 0<a) (hb : 0<b) (hd : 0<area99 a b c d)
    (hx : P^a*Q^b ≡ 1 [MOD 2^i*3^j] ∨ 2^i*3^j∣P^a*Q^b+1)
    (hy : P^c*Q^d ≡ 1 [MOD 2^i*3^j] ∨ 2^i*3^j∣P^c*Q^d+1) :
    (2^i*3^j)^3 < 4*(P^a*Q^b)^2*(area99 a b c d)^3 := by
  obtain ⟨W,hw,he⟩ := cofactor102 hp hPQ ha hb
  have hh := smoothDet102 hp ha hd (signs102 hx) (signs102 hy)
  rw [he] at hx ⊢
  exact cubeTransfer102 hp hw hd hh hx

theorem smoothRight102 {x y P Q a b c d i j : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ t : ℕ, t≤2 → Stage98.same98 (x+t) (y+t))
    (hX : x+1=2^i*3^j) (hY : x+1∣y+1)
    (hp : 1<P) (hPQ : P<Q) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (he : x+2=P^a*Q^b) (hf : y+2=P^c*Q^d) :
    P<area99 a b c d ∧ x+1<(area99 a b c d)^3 := by
  have hd : 0<area99 a b c d := by
    by_contra! h
    unfold area99 at h
    have hh : (a:ℤ)*d=c*b := by omega
    have hn : a*d=c*b := by exact_mod_cast hh
    apply Stage98.rankTwo98 hx hxy hs (by decide : 2≤2) hc ha
    rw [he,hf,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,
      mul_comm b c,←hn,mul_comm d a,mul_comm c a]
  have h1 : P^a*Q^b ≡ 1 [MOD 2^i*3^j] := by
    rw [←he,←hX]
    simpa only [zero_add] using (dvd_refl (x+1)).modEq_zero_nat.add_right 1
  have h2 : P^c*Q^d ≡ 1 [MOD 2^i*3^j] := by
    rw [←hf,←hX]
    simpa only [zero_add] using hY.modEq_zero_nat.add_right 1
  have hh := smoothDet102 hp ha hd (signs102 (Or.inl h1)) (signs102 (Or.inl h2))
  rw [←hX] at hh
  obtain ⟨W,hw,hw'⟩ := cofactor102 hp hPQ ha hb
  exact rightTransfer102 hp hw hd hh (hw'.symm.trans he.symm)

end Stage102
