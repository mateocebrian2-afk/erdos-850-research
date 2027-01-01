import Grid92
import Residues92
import One91

namespace Stage93
open Stage90 Stage91 Stage92
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

/-- At small prime excess the upper multiplicity is at least 21.
    For 4 and 9 use the eighteenth power. The sixteenth suffices elsewhere. -/
private def modPair (a : ℕ) :=
  if a = 2 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 11 ∨ a = 13 then a^21
  else if a = 4 ∨ a = 9 then a^18 else a^16

private def limitPair (a b : ℕ) :=
  7573500^2 * (a*b*(b-1))^6 / modPair a

private def cellPair (a b : ℕ) : Bool :=
  a.gcd b != 1 || valid92 (modPair a) (modPair b)
    (longCandidate (modPair a) (modPair b)) (limitPair a b)

private def gridPair : Bool :=
  (List.range' 5 1020).all fun a => (List.range' 2 (a-2)).all (cellPair a)

private theorem checked : gridPair = true := by native_decide


private def pairData (a U : ℕ) : Prop :=
  modPair a ∣ U ∧ (a=4 → 2^37 ∣ U) ∧ (a=3 → 3^23 ∣ U → 3^24 ∣ U)

private theorem data93 {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (H : ∀ p : ℕ, p.Prime → p∣y → 3*y.factorization p < 16*x.factorization p) :
    pairData (upperPart90 x y) y := by
  let e := upperPart90 x y
  have val (p : ℕ) : e.factorization p = y.factorization p - 5*x.factorization p := by
    unfold e upperPart90
    rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd hy.ne' (by positivity),Nat.factorization_pow]
    simp only [Finsupp.tsub_apply,Finsupp.smul_apply,Finsupp.inf_apply,smul_eq_mul]
    omega
  have primePow (hp : e.Prime) : e^21 ∣ y := by
    have hu := H e hp (upperDvd91 x y)
    have hv := val e
    rw [hp.factorization_self] at hv
    exact (hp.pow_dvd_iff_le_factorization hy.ne').mpr (by omega)
  have squarePow {p : ℕ} (hp : p.Prime) (he : e=p^2) : p^37 ∣ y := by
    have hv := val p
    rw [he,Nat.factorization_pow_self hp] at hv
    have hu := H p hp (Nat.dvd_of_factorization_pos (by omega : y.factorization p ≠ 0))
    exact (hp.pow_dvd_iff_le_factorization hy.ne').mpr (by omega)
  change pairData e y
  refine ⟨?_,fun ht => squarePow Nat.prime_two ht,?_⟩
  · unfold modPair
    split
    next ht =>
      apply primePow
      rcases ht with ht|ht|ht|ht|ht|ht <;> rw [ht] <;> decide
    split
    next ht =>
      rcases ht with ht|ht
      · rw [ht]
        exact (by decide : (4:ℕ)^18 ∣ 2^37).trans (squarePow Nat.prime_two ht)
      rw [ht]
      exact (by decide : (9:ℕ)^18 ∣ 3^37).trans (squarePow Nat.prime_three ht)
    have he := Nat.pos_of_dvd_of_pos (upperDvd91 x y) hy
    change 0<e at he
    apply (Nat.factorization_le_iff_dvd (by positivity) hy.ne').mp
    rw [Nat.factorization_pow]
    intro p
    simp only [Finsupp.smul_apply,smul_eq_mul,val]
    by_cases hz : y.factorization p = 0
    · omega
    have hp : p.Prime := by
      by_contra hn
      exact hz (Nat.factorization_eq_zero_of_not_prime y hn)
    have hu := H p hp (Nat.dvd_of_factorization_pos hz)
    omega
  intro ht hd
  have hv := val 3
  rw [ht,Nat.prime_three.factorization_self] at hv
  rw [Nat.prime_three.pow_dvd_iff_le_factorization hy.ne'] at hd ⊢
  omega

private def remPair (k : ℕ) :=
  ((k + 2^37 - 2) * 730673671687771258881) % (2^37*3^21)

/-- The only size-compatible CRT representative for excesses four
    and three has 3-adic order 23 instead of 1 modulo 5. -/
private theorem fourThree {U V d : ℕ} (hd : d=1 ∨ d=2)
    (hdiff : U+d=V ∨ V+d=U)
    (hV : V ≤ 7573500^2 * 12^6) (hu : pairData 4 U) (hv : pairData 3 V) : False := by
  have ha := hu.2.1 rfl
  have hb := hv.1
  simp only [modPair, or_true, true_or, if_true] at hb
  obtain ⟨i,j,hi,hj,hn,he⟩ : ∃ i j : ℕ, i≤2 ∧ j≤2 ∧ i≠j ∧ V+i=U+j := by
    clear hu hv ha hb hV
    rcases hdiff with h|h
    · exact ⟨0,d,by omega,by omega,by omega,by omega⟩
    exact ⟨d,0,by omega,by omega,by omega,by omega⟩
  have t : ∀ i j : Fin 3, i.val ≠ j.val →
      (remPair (j.val+2-i.val) + i.val) % 2^37 = j.val % 2^37 ∧
      remPair (j.val+2-i.val) % 3^21 = 0 ∧
      (remPair (j.val+2-i.val) ≤ 7573500^2 * 12^6 →
        3^23 ∣ remPair (j.val+2-i.val) ∧ ¬3^24 ∣ remPair (j.val+2-i.val)) := by decide +kernel
  obtain ⟨ht,hu',hv'⟩ := t ⟨i,Nat.lt_succ_of_le hi⟩ ⟨j,Nat.lt_succ_of_le hj⟩ hn
  have hh : V+i ≡ j [MOD 2^37] := by
    rw [he]
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr ha).add_right j
  have hc : V ≡ remPair (j+2-i) [MOD 2^37*3^21] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide +kernel : (2^37).Coprime (3^21))).mp
      ⟨Nat.ModEq.add_right_cancel' i (hh.trans
        (show remPair (j+2-i) + i ≡ j [MOD 2^37] from ht).symm),
       (Nat.modEq_zero_iff_dvd.mpr hb).trans
        (show remPair (j+2-i) ≡ 0 [MOD 3^21] from hu').symm⟩
  have heq : V = remPair (j+2-i) :=
    hc.eq_of_lt_of_lt (hV.trans_lt (by decide)) (Nat.mod_lt _ (by decide))
  have hr : 3^23 ∣ V ∧ ¬3^24 ∣ V := by
    rw [heq] at hV ⊢
    exact hv' hV
  exact hr.2 (hv.2.2 rfl hr.1)



private theorem reject93 {a b c U V d : ℕ} (ha : 4 ≤ a) (ht : a ≤ 1024)
    (hb : 2 ≤ b) (hba : b < a) (hc : 1 ≤ c) (hcb : c < b)
    (hab : a.Coprime b) (hac : a.Coprime c)
    (hd : d=1 ∨ d=2) (hdiff : U+d=V ∨ V+d=U)
    (hU : U ≤ 7573500^2 * (a*b*c)^6) (hV : V ≤ 7573500^2 * (a*b*c)^6)
    (hu : pairData a U) (hv : pairData b V) : False := by
  by_cases h4 : a = 4
  · subst a
    have h3 : b=3 := by
      by_contra hn
      rw [show b=2 by omega] at hab
      exact (by decide : ¬ (4:ℕ).Coprime 2) hab
    subst b
    have h1 : c=1 := by
      by_contra hn
      rw [show c=2 by omega] at hac
      exact (by decide : ¬ (4:ℕ).Coprime 2) hac
    subst c
    exact fourThree hd hdiff hV hu hv
  have hr := List.all_eq_true.mp checked a
    (List.mem_range'.mpr ⟨a-5,by omega,by omega⟩)
  have he := List.all_eq_true.mp hr b
    (List.mem_range'.mpr ⟨b-2,by omega,by omega⟩)
  have hg : a.gcd b = 1 := hab
  simp only [cellPair,hg,bne_self_eq_false,Bool.false_or,valid92,
    Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨hi,h1⟩,h2⟩,h3⟩,h4'⟩ := he
  obtain ⟨k,hk⟩ := hu.1
  have hh : k ≤ limitPair a b := by
    have hA : 0 < modPair a := by unfold modPair; split_ifs <;> positivity
    apply (Nat.le_div_iff_mul_le hA).mpr
    rw [mul_comm,←hk]
    exact hU.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _))
  have hB : 2 ≤ modPair b := by
    unfold modPair
    split_ifs <;> exact hb.trans (Nat.le_self_pow (by decide) _)
  apply avoid92 hB hh hd hi h1 h2 h3 h4'
  rw [←hk]
  rcases hdiff with h|h
  · exact Or.inl (h.symm ▸ hv.1)
  right
  rw [←h]
  simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hv.1).add_right d

private theorem smaller93 {a b : ℕ} (h : a ≤ b) (hb : 2 ≤ b) (hc : a.Coprime b) :
    a < b := by
  rcases h.eq_or_lt with rfl|e
  · simp [Nat.Coprime] at hc
    omega
  exact e

private theorem big93 {a b c : ℕ} (h6 : a*b*c ≠ 6) (hba : b<a) (hcb : c<b) (hc : 1≤c) :
    4 ≤ a := by
  by_contra! h
  apply h6
  rw [show a=3 by omega,show b=2 by omega,show c=1 by omega]

private theorem cap93 {a u : ℕ} (hu : 0 < u) (ht : u ≤ 2^160)
    (hd : pairData a u) : a ≤ 1024 := by
  have hh : a^16 ≤ modPair a := by
    unfold modPair
    split_ifs
    · exact Nat.pow_le_pow_right (by omega) (by decide)
    · exact Nat.pow_le_pow_right (by omega) (by decide)
    exact le_rfl
  by_contra! h
  exact (by decide : ¬ (1025:ℕ)^16 ≤ 2^160)
    ((Nat.pow_le_pow_left (show 1025 ≤ a by omega) 16).trans
      (hh.trans ((Nat.le_of_dvd hu hd.1).trans ht)))

private theorem twoTight93 {a b c z d : ℕ} (hz : 0 < z)
    (hm : z+d ≤ 7573500^2 * (a*b*c)^6) (ht : z+d ≤ 2^160) (h6 : a*b*c ≠ 6)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (hd : d=1 ∨ d=2) (h0 : pairData a z) (h1 : pairData b (z+d))
    (hca : c ≤ a) (hcb : c ≤ b) : a = 1 ∨ b = 1 := by
  by_contra! h
  have ha2 : 2 ≤ a := by omega
  have hb2 : 2 ≤ b := by omega
  rcases le_total b a with hba|hab'
  · have hba' := smaller93 hba ha2 hab.symm
    have hcb' := smaller93 hcb hb2 hbc.symm
    exact reject93 (big93 h6 hba' hcb' hc) (cap93 hz (by omega) h0) hb2 hba' hc hcb'
      hab hac hd (Or.inl rfl) (by omega) hm h0 h1
  rw [mul_comm a b] at hm h6
  have hab'' := smaller93 hab' hb2 hab
  have hca' := smaller93 hca ha2 hac.symm
  exact reject93 (big93 h6 hab'' hca' hc) (cap93 (by omega) ht h1) ha2 hab'' hc hca'
    hab.symm hbc hd (Or.inr rfl) hm (by omega) h1 h0


private theorem twoOnes93 {y u v w : ℕ} (hy : 0 < y)
    (hm : y+1 < 7573500^2 * (u*v*w)^6) (ht : y+1 < 2^160) (h6 : u*v*w ≠ 6)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (huv : u.Coprime v) (huw : u.Coprime w) (hvw : v.Coprime w)
    (h0 : pairData u y) (h1 : pairData v (y+1)) (h2 : pairData w (y+2)) :
    (u=1 ∧ v=1) ∨ (u=1 ∧ w=1) ∨ (v=1 ∧ w=1) := by
  have hUV := twoTight93 (a:=u) (b:=v) (c:=w) (d:=1)
    hy hm.le ht.le h6 hu hv hw huv huw hvw (Or.inl rfl) h0 h1
  have hUW := twoTight93 (a:=u) (b:=w) (c:=v) (d:=2) hy
    (by rw [mul_right_comm u w v]; omega) (by omega) (by rwa [mul_right_comm u w v])
    hu hw hv huw huv hvw.symm (Or.inr rfl) h0 h2
  have hVW := twoTight93 (a:=v) (b:=w) (c:=u) (d:=1) (Nat.succ_pos y)
    (by rw [show v*w*u = u*v*w by ring]; omega) (by omega) (by rwa [show v*w*u = u*v*w by ring])
    hv hw hu hvw huv.symm huw.symm (Or.inl rfl) h1 h2
  omega

/-- Under the strict 16/3 slope and the height cap there can be only one
    nontrivial local excess, provided the total excess is not six. -/
theorem pair93 {x y : ℕ} (hx : 0 < x) (hxy : x < y) (hY : (x+1)^2 ≤ y+1)
    (ht : y+1 < 2^160) (h2 : 2∣y → 2∣x)
    (H : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime →
      p∣y+i → 3*(y+i).factorization p < 16*(x+i).factorization p)
    (h6 : excess90 x y ≠ 6) :
    ∀ i : ℕ, i≤2 → 1<upperPart90 (x+i) (y+i) →
      upperPart90 (x+i) (y+i) = excess90 x y := by
  have hy : 0<y := hx.trans hxy
  have hm := upperSquare91 hx hxy hY h2
  have pos (i : ℕ) (hi : i≤2) : 1 ≤ upperPart90 (x+i) (y+i) :=
    Nat.pos_of_dvd_of_pos (upperDvd91 _ _) (by omega)
  have D (i : ℕ) (hi : i≤2) := data93 (by omega : 0<x+i) (by omega : 0<y+i) (H i hi)
  rw [excessProduct91 h2] at hm h6 ⊢
  have hh := twoOnes93 hy hm ht h6 (pos 0 (by decide)) (pos 1 (by decide)) (pos 2 (by decide))
    (adjacent91 _ _) (endpoints91 h2) (adjacent91 (x+1) (y+1))
    (D 0 (by decide)) (D 1 (by decide)) (D 2 (by decide))
  intro i hi hu
  rcases (by omega : i=0 ∨ i=1 ∨ i=2) with rfl|rfl|rfl <;>
    rcases hh with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> simp only [a,b,Nat.add_zero,one_mul,mul_one] at * <;> omega

end Stage93
#print axioms Stage93.pair93

