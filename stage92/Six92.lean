import One91

namespace Stage92
open Stage90 Stage91
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem fromExcess6 {x y p : ℕ} (hp : p.Prime) (he : p ∣ excess90 x y)
    (hd : ∀ i : ℕ, i≤2 → (upperPart90 (x+i) (y+i))^21 ∣ y+i) :
    ∃ i : ℕ, i≤2 ∧ p^21 ∣ y+i := by
  have ht : p ∣ upperPart90 x y * (upperPart90 (x+1) (y+1) * upperPart90 (x+2) (y+2)) :=
    he.trans ((Nat.lcm_dvd_mul _ _).trans (mul_dvd_mul (dvd_refl _) (Nat.lcm_dvd_mul _ _)))
  rw [hp.dvd_mul,hp.dvd_mul] at ht
  rcases ht with h|h|h
  · exact ⟨0,by decide,(pow_dvd_pow_of_dvd h 21).trans (hd 0 (by decide))⟩
  · exact ⟨1,by decide,(pow_dvd_pow_of_dvd h 21).trans (hd 1 (by decide))⟩
  · exact ⟨2,by decide,(pow_dvd_pow_of_dvd h 21).trans (hd 2 (by decide))⟩

/-- At the position j divisible by 3^21, the CRT residue depends only
    on the difference j-i. Its five possible values are indexed by j+2-i. -/
private def rem6 (k : ℕ) :=
  ((k + 2^21 - 2) * 19656708706009089) % (2^21*3^21)

private theorem crt6 {y i j : ℕ} (hi : i≤2) (hj : j≤2)
    (ha : 2^21 ∣ y+i) (hb : 3^21 ∣ y+j) :
    (y+j) % (2^21*3^21) = rem6 (j+2-i) := by
  have t : ∀ i j : Fin 3,
      (rem6 (j.val+2-i.val) + i.val) % 2^21 = j.val % 2^21 ∧
      rem6 (j.val+2-i.val) % 3^21 = 0 := by decide +kernel
  obtain ⟨ht,hu⟩ := t ⟨i,by omega⟩ ⟨j,by omega⟩
  have hh : y+j+i ≡ j [MOD 2^21] := by
    simpa only [zero_add, add_right_comm y i j] using
      (Nat.modEq_zero_iff_dvd.mpr ha).add_right j
  have hc : y+j ≡ rem6 (j+2-i) [MOD 2^21*3^21] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : (2^21).Coprime (3^21))).mp
      ⟨Nat.ModEq.add_right_cancel' i (hh.trans
        (show rem6 (j+2-i) + i ≡ j [MOD 2^21] from ht).symm),
       (Nat.modEq_zero_iff_dvd.mpr hb).trans
        (show rem6 (j+2-i) ≡ 0 [MOD 3^21] from hu).symm⟩
  unfold Nat.ModEq at hc
  exact hc.trans (Nat.mod_eq_of_lt (show rem6 (j+2-i) < 2^21*3^21 from
    Nat.mod_lt _ (by decide)))

private def rejects (Y X : ℕ) : Bool :=
  X < 2^27-1 || (6*(X+1)^5 % (Y+1) != 0 && 6*(X-1)^5 % (Y-1) != 0)

/-- Try all products of primes in the support of Y, starting from rad(Y).
    Exhaustion of the recursion budget counts as a failed check. -/
private def check6 (Y : ℕ) : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => false
  | _+1, [], m => rejects Y m
  | n+1, p::ps, m =>
    (1635876000 < m) || (check6 Y n ps m && check6 Y n (p::ps) (m*p))

private def screen6 (Y : ℕ) : Bool :=
  (Y < 2^54-1) || (7573500^2*6^6 < Y) ||
    check6 Y 44 Y.primeFactorsList.dedup (rad91 Y)

private theorem table6 : (List.range 5).all (fun k =>
    (List.range 122).all (fun n => screen6 (rem6 k + (2^21*3^21)*n))) = true := by
  native_decide

private theorem checkSound6 {Y f m z : ℕ} {ps : List ℕ}
    (hz : 0 < z) (hu : m*z ≤ 1635876000)
    (hs : ∀ q : ℕ, q.Prime → q ∣ z → q ∈ ps)
    (hc : check6 Y f ps m = true) : rejects Y (m*z) = true := by
  induction f generalizing m z ps with
  | zero => simp [check6] at hc
  | succ f ih =>
    cases ps with
    | nil =>
      have h : z = 1 := by
        by_contra hn
        obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hn
        exact List.not_mem_nil (hs q hq hd)
      rw [h, mul_one]
      exact hc
    | cons p ps =>
      have hm : m ≤ 1635876000 := (Nat.le_mul_of_pos_right _ hz).trans hu
      simp only [check6, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hc
      have hh := hc.resolve_left (not_lt.mpr hm)
      by_cases hp : p ∣ z
      · obtain ⟨w,rfl⟩ := hp
        rw [←mul_assoc] at hu ⊢
        exact ih (Nat.pos_of_mul_pos_left hz) hu
          (fun q hq h => hs q hq (dvd_mul_of_dvd_right h p)) hh.2
      · exact ih hz hu (fun q hq h =>
          (List.mem_cons.mp (hs q hq h)).resolve_left (by rintro rfl; contradiction)) hh.1

private theorem screenSound6 {X Y : ℕ} (hX : 2^27-1 ≤ X) (hX' : X ≤ 1635876000)
    (hY : 2^54-1 ≤ Y) (hY' : Y ≤ 7573500^2*6^6)
    (hs : ∀ p : ℕ, p.Prime → (p∣X ↔ p∣Y))
    (ht : screen6 Y = true) :
    ¬ (Y+1 ∣ 6*(X+1)^5 ∨ Y-1 ∣ 6*(X-1)^5) := by
  simp only [screen6,Bool.or_eq_true,decide_eq_true_eq] at ht
  have hc := ht.resolve_left (not_or.mpr ⟨not_lt.mpr hY,not_lt.mpr hY'⟩)
  have he : Y.primeFactors = X.primeFactors := by
    ext p
    rw [Nat.mem_primeFactors,Nat.mem_primeFactors]
    exact ⟨fun ⟨hp,hd,_⟩ => ⟨hp,(hs p hp).mpr hd,by omega⟩,
      fun ⟨hp,hd,_⟩ => ⟨hp,(hs p hp).mp hd,by omega⟩⟩
  have hd : rad91 Y ∣ X := by
    rw [rad91,he]
    exact Nat.prod_primeFactors_dvd X
  obtain ⟨z,hz⟩ := hd
  have hp : 0 < z := Nat.pos_of_mul_pos_left (show 0 < rad91 Y*z by omega)
  have hq (q : ℕ) (hq : q.Prime) (h : q ∣ z) : q ∈ Y.primeFactorsList.dedup := by
    apply List.mem_dedup.mpr
    exact (Nat.mem_primeFactorsList (by omega : Y ≠ 0)).mpr
      ⟨hq,(hs q hq).mp (by rw [hz]; exact dvd_mul_of_dvd_right h _)⟩
  have H := checkSound6 hp (by rw [←hz]; exact hX') hq hc
  rw [←hz] at H
  simp only [rejects,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,bne_iff_ne] at H
  simp only [Nat.dvd_iff_mod_eq_zero,not_or]
  exact H.resolve_left (not_lt.mpr hX)

/-- The CRT leaves five possible residues for y+j, where 3^21 divides
    this entry. On every surviving height, both adjacent divisibilities
    fail for every lower entry with the same prime support. -/
theorem sixTotal92 {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (he : excess90 x y = 6)
    (hd : ∀ i : ℕ, i≤2 → (upperPart90 (x+i) (y+i))^21 ∣ y+i) : False := by
  have hu := upperSquare91 (by omega) hxy hY (hs 0 (by decide) 2 Nat.prime_two).mpr
  rw [he] at hu
  have hX : x+1 < 1635876000 :=
    (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (hY.trans_lt hu)
  have hl := (Nat.pow_le_pow_left hx 2).trans hY
  obtain ⟨i,hi,ha⟩ := fromExcess6 Nat.prime_two (by rw [he];decide) hd
  obtain ⟨j,hj,hb⟩ := fromExcess6 Nat.prime_three (by rw [he];decide) hd
  have hr := crt6 hi hj ha hb
  have ht := List.all_eq_true.mp table6 (j+2-i) (List.mem_range.mpr (by omega))
  have hn : (y+j)/(2^21*3^21) < 122 := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
  have ht' := List.all_eq_true.mp ht _ (List.mem_range.mpr hn)
  rw [←hr,Nat.mod_add_div] at ht'
  apply screenSound6 (by omega) (by omega) (by omega) (by omega) (hs j hj) ht'
  have H := (common91 (x:=x) (by omega : 0<y)).2
  rw [he] at H
  by_cases hj0 : j = 0
  · subst j
    exact Or.inl (H 1 (by decide))
  right
  rw [show y+j-1 = y+(j-1) by omega,show x+j-1 = x+(j-1) by omega]
  exact H (j-1) (by omega)

end Stage92
#print axioms Stage92.sixTotal92
