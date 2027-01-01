import Inter96

/-! A quantitative Størmer obstruction. Each prime step of a Pell power uses
    a distinct new prime of at least the size of the step, with multiplicity
    in the index counted. The kernel need not be squarefree. -/
namespace Stage96
set_option maxHeartbeats 1500000

private theorem sineDiff {W g : ℕ} (hg : W^2=g+1) {i j : ℕ} (h : i ≤ j) :
    sin96 W g i*cos96 W g j + sin96 W g (j-i) = sin96 W g j*cos96 W g i := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left,(addition96 W g i d).1,(addition96 W g i d).2]
  nlinarith only [congrArg (· * sin96 W g d) (norm96 hg i)]

private theorem sineProd {W g : ℕ} (hg : W^2=g+1) {i j : ℕ} (h : i ≤ j) :
    (sin96 W g i)^2 + sin96 W g (j+i)*sin96 W g (j-i) = (sin96 W g j)^2 := by
  have he := sineDiff hg h
  rw [(addition96 W g j i).2]
  nlinarith only [congrArg (· ^ 2) he,congrArg (· * sin96 W g (j-i)) he,
    congrArg (· * (sin96 W g j)^2) (norm96 hg i),
    congrArg (· * (sin96 W g i)^2) (norm96 hg j)]

private theorem rank {W g q p : ℕ} (hg : W^2=g+1) (hq : q.Prime)
    (hd : p ∣ sin96 W g q) (hp : p.Prime) {n : ℕ} (hn : 0<n)
    (hs : p ∣ sin96 W g n) : q ≤ n := by
  have H : ∃ t, 0<t ∧ p ∣ sin96 W g t := ⟨q,hq.pos,hd⟩
  let r := Nat.find H
  have hr : 0<r ∧ p ∣ sin96 W g r := Nat.find_spec H
  have aux (k : ℕ) (hk : p ∣ sin96 W g k) : r ∣ k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases Nat.eq_zero_or_pos k with h0|h1
      · rw [h0]; exact dvd_zero _
      have hle : r ≤ k := Nat.find_min' H ⟨h1,hk⟩
      have hd' : p ∣ sin96 W g (k-r) := by
        apply (Nat.dvd_add_right (dvd_mul_of_dvd_left hr.2 (cos96 W g k))).mp
        rw [sineDiff hg hle]
        exact dvd_mul_of_dvd_left hk _
      have := ih (k-r) (by omega) hd'
      simpa only [Nat.sub_add_cancel hle] using dvd_add this (dvd_refl r)
  have he := hq.eq_one_or_self_of_dvd r (aux q hd)
  rcases he with e|e
  · have := hr.2
    rw [e,sinOne96] at this
    exact (hp.not_dvd_one this).elim
  exact e ▸ (Nat.find_min' H ⟨hn,hs⟩ : r ≤ n)

private def folded (p z : ℕ) := min (z%p) (p-z%p)

private theorem foldedSq (p z : ℕ) (hp : 0<p) :
    folded p z ^ 2 ≡ z^2 [MOD p] := by
  unfold folded
  apply Nat.ModEq.trans _ ((Nat.mod_modEq z p).pow 2)
  rcases le_total (z%p) (p-z%p) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h]
  have hr := Nat.sub_add_cancel (Nat.mod_lt z hp).le
  have hd := Nat.pow_le_pow_left h 2
  exact (Nat.modEq_iff_dvd' hd).mpr (by
    refine ⟨2*(z%p)-p,?_⟩
    rw [Nat.sub_eq_iff_eq_add hd]
    have := Nat.sub_add_cancel (show p ≤ 2*(z%p) by omega)
    nlinarith only [congrArg (· ^2) hr,congrArg (· * p) this,congrArg (· * (z%p)) hr])

/-- For a prime index q, every prime divisor p of S_q satisfies q ≤ p.
    Fold the residues of S_i modulo sign, and use S_{j+i} S_{j−i}=S_j²−S_i². -/
theorem rankBound96 {W g q p : ℕ} (hg : W^2=g+1) (hq : q.Prime)
    (hp : p.Prime) (hd : p ∣ sin96 W g q) : q ≤ p := by
  rcases hp.eq_two_or_odd with e|e
  · subst p
    apply rank hg hq hd Nat.prime_two (by decide)
    rw [sinSucc96,cosOne96,sinOne96,mul_one,←two_mul]
    exact dvd_mul_right _ _
  let f (i : ℕ) := folded p (sin96 W g i)
  have hc : (Finset.range (p/2+1)).card < (Finset.range (p/2+2)).card := by simp
  have hm : Set.MapsTo f (↑(Finset.range (p/2+2))) (↑(Finset.range (p/2+1))) := by
    intro i _
    change f i ∈ Finset.range _
    apply Finset.mem_range.mpr
    unfold f folded
    omega
  obtain ⟨i,hi,j,hj,hij,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hm
  have H (a b : ℕ) (hab : a<b) (hb : b<p/2+2) (he : f a = f b) : q ≤ p := by
    have hs : (sin96 W g a)^2 ≡ (sin96 W g b)^2 [MOD p] := by
      apply Nat.ModEq.trans (foldedSq _ _ hp.pos).symm
      change f a ^ 2 ≡ _ [MOD p]
      rw [he]
      exact foldedSq _ _ hp.pos
    have hv := sineProd hg hab.le
    have hdiv := (Nat.modEq_iff_dvd' (show (sin96 W g a)^2 ≤ (sin96 W g b)^2 by omega)).mp hs
    rw [←hv,Nat.add_sub_cancel_left] at hdiv
    rcases hp.dvd_mul.mp hdiv with h|h
    · exact (rank hg hq hd hp (by omega) h).trans (by omega)
    exact (rank hg hq hd hp (by omega) h).trans (by omega)
  rcases lt_or_gt_of_ne hij with h|h
  · exact H i j h (Finset.mem_range.mp hj) he
  exact H j i h (Finset.mem_range.mp hi) he.symm

theorem composition96 (W g i j : ℕ) :
    let U := cos96 W g i
    let V := sin96 W g i
    cos96 W g (i*j) = cos96 U (g*V^2) j ∧
    sin96 W g (i*j) = V * sin96 U (g*V^2) j := by
  dsimp only
  induction j with
  | zero => simp
  | succ j ih =>
    rw [mul_add,mul_one,(addition96 W g (i*j) i).1,(addition96 W g (i*j) i).2,
      cosSucc96,sinSucc96,ih.1,ih.2]
    constructor <;> ring

private theorem aboveOne {W : ℕ} (hw : 1<W) (g i : ℕ) :
    0 < cos96 W g i ∧ (0<i → 1 < cos96 W g i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [cosSucc96]
    have := Nat.le_mul_of_pos_right W ih.1
    omega

/-- Each prime index step uses a distinct prime of A outside g, at least
    as large as the step. No factor two is needed in the product. -/
theorem index96 {W g k Y A : ℕ} (hw : 1<W) (hg : W^2=g+1)
    (ha : Y^2=A+1) (hy : Y=cos96 W g k) :
    k ≤ ∏ p ∈ A.primeFactors \ g.primeFactors, p := by
  induction k using Nat.strong_induction_on generalizing W g with
  | h k ih =>
    rcases le_or_gt k 1 with hl|hk
    · refine hl.trans (Finset.one_le_prod' ?_)
      intro p hp
      exact (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos
    obtain ⟨q,hq,hqk⟩ := Nat.exists_prime_and_dvd hk.ne'
    obtain ⟨p,hp,hds,hn⟩ := freshPell96 hw hg hq.one_lt
    have hqp := rankBound96 hg hq hp hds
    obtain ⟨j,hj⟩ := hqk
    have hjk : j<k := by
      have hpos : 0<j := by by_contra! h; simp [show j=0 by omega] at hj; omega
      exact hj ▸ (by nlinarith [hq.two_le] : j<q*j)
    let U := cos96 W g q
    let B := g*(sin96 W g q)^2
    have hu : 1<U := (aboveOne hw g q).2 hq.pos
    have hb : U^2=B+1 := norm96 hg q
    have hB : 0<B := by nlinarith
    have hY : Y=cos96 U B j := by rw [hy,hj,(composition96 W g q j).1]
    have hh := ih j hjk hu hb hY
    have hBA : B ∣ A := by
      have he := norm96 hb j
      rw [←hY,ha] at he
      exact ⟨(sin96 U B j)^2, Nat.add_right_cancel he⟩
    have hA : 0<A := by
      have hy' := (aboveOne hw g k).2 (by omega)
      rw [←hy] at hy'
      nlinarith only [ha,hy']
    have hpb : p ∣ B := dvd_mul_of_dvd_right (dvd_pow hds (by decide)) _
    have hpp : p ∈ B.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpb,hB.ne'⟩
    have hsub : insert p (A.primeFactors \ B.primeFactors) ⊆
        A.primeFactors \ g.primeFactors := by
      intro r hr
      rcases Finset.mem_insert.mp hr with e|h
      · subst r
        exact Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpb.trans hBA,hA.ne'⟩,
          fun h => hn (Nat.dvd_of_mem_primeFactors h)⟩
      obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp h
      refine Finset.mem_sdiff.mpr ⟨h1,fun h => h2 ?_⟩
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h,
        dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors h) _,hB.ne'⟩
    have hpout : p ∉ A.primeFactors \ B.primeFactors :=
      fun h => (Finset.mem_sdiff.mp h).2 hpp
    calc
      k = q*j := hj
      _ ≤ p*(∏ r ∈ A.primeFactors \ B.primeFactors, r) := Nat.mul_le_mul hqp hh
      _ = ∏ r ∈ insert p (A.primeFactors \ B.primeFactors), r :=
        by rw [Finset.prod_insert hpout]
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le' hsub (fun r hr _ =>
        (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1).pos)

end Stage96
