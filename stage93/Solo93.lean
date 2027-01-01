import One91

namespace Stage93
open Stage90 Stage91
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-- At one position remove b and e b^5 from the lower and upper entries.
    The cofactors have identical prime supports when b divides e^4. -/
theorem cofactor93 {X Y e b k : ℕ} (he : 0 < e) (hb : 0 < b) (hd : b ∣ e^4)
    (hs : ∀ p : ℕ, p.Prime → (p∣X ↔ p∣Y))
    (hu : upperPart90 X Y = e) (hk : Y = e*b^5*k) :
    ∃ m : ℕ, X = b*m ∧ k ∣ m^5 ∧ ∀ p : ℕ, p.Prime → p∣m → p∣k := by
  have split := split91 X Y
  rw [hu] at split
  have hg : Nat.gcd Y (X^5) = b^5*k := by
    apply Nat.eq_of_mul_eq_mul_left he
    rw [split,hk,←mul_assoc]
  have hx : b ∣ X := by
    apply (Nat.pow_dvd_pow_iff (by decide : 5 ≠ 0)).mp
    have h : b^5 ∣ Nat.gcd Y (X^5) := ⟨k,hg⟩
    exact h.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨m,hm⟩ := hx
  refine ⟨m,hm,?_,?_⟩
  · have h := Nat.gcd_dvd_right Y (X^5)
    rw [hg,hm,mul_pow] at h
    exact Nat.dvd_of_mul_dvd_mul_left (by positivity) h
  intro p hp hpm
  have hy : p ∣ Y := (hs p hp).mp (by rw [hm];exact dvd_mul_of_dvd_right hpm _)
  rw [hk] at hy
  rcases hp.dvd_mul.mp hy with h|h
  · have hpe : p ∣ e := (hp.dvd_mul.mp h).elim id (fun h' =>
      hp.dvd_of_dvd_pow ((hp.dvd_of_dvd_pow h').trans hd))
    have hg' : b^5*p ∣ Nat.gcd Y (X^5) := by
      apply Nat.dvd_gcd
      · rw [hk, mul_comm e (b^5)]
        exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl _) hpe) _
      rw [hm,mul_pow]
      exact mul_dvd_mul (dvd_refl _) (hpm.trans (dvd_pow_self _ (by decide : 5 ≠ 0)))
    rw [hg] at hg'
    exact Nat.dvd_of_mul_dvd_mul_left (by positivity) hg'
  exact h

private def rejects (e b k m : ℕ) : Bool :=
  b*m > 7573500*e^3 || b*m+1 < 2^27 ||
    (e*(b*m+1)^5 % (e*b^5*k+1) != 0 && e*(b*m-1)^5 % (e*b^5*k-1) != 0)

/-- Include another copy of a prime, or discard that prime and continue.
    Failure to finish in the allowed depth rejects the entire certificate. -/
private def check (e b k : ℕ) : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => false
  | _+1, [], m => rejects e b k m
  | n+1, p::ps, m =>
    (7573500*e^3 < b*m) || (check e b k n ps m && check e b k n (p::ps) (m*p))

private def screen (e b k : ℕ) : Bool :=
  e*b^5*k+1 < 2^54 ||
    let ps := k.primeFactorsList.dedup.reverse
    check e b k 32 ps ps.prod

private def table (e b : ℕ) : Bool :=
  (List.range (7573500^2*e^6 / (e*b^5) + 1)).all (screen e b)

private theorem checkSound {e b k f m z : ℕ} {ps : List ℕ}
    (hz : 0 < z) (hu : b*(m*z) ≤ 7573500*e^3)
    (hs : ∀ q : ℕ, q.Prime → q ∣ z → q ∈ ps)
    (hc : check e b k f ps m = true) : rejects e b k (m*z) = true := by
  induction f generalizing m z ps with
  | zero => simp [check] at hc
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
      have hm : b*m ≤ 7573500*e^3 :=
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hz)).trans hu
      simp only [check,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at hc
      have hh := hc.resolve_left (not_lt.mpr hm)
      by_cases hp : p ∣ z
      · obtain ⟨w,rfl⟩ := hp
        rw [←mul_assoc m] at hu ⊢
        exact ih (Nat.pos_of_mul_pos_left hz) hu
          (fun q hq h => hs q hq (dvd_mul_of_dvd_right h p)) hh.2
      · exact ih hz hu (fun q hq h =>
          (List.mem_cons.mp (hs q hq h)).resolve_left (by rintro rfl; contradiction)) hh.1

theorem screen93 {e b m k : ℕ} (ht : table e b = true) (hk : 0 < k) (hm : 0 < m)
    (hkL : 2^54 ≤ e*b^5*k+1) (hkU : k ≤ 7573500^2*e^6 / (e*b^5))
    (hmL : 2^27 ≤ b*m+1) (hmU : b*m ≤ 7573500*e^3)
    (hkm : k ∣ m^5) (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ k) :
    ¬ (e*b^5*k+1 ∣ e*(b*m+1)^5 ∨ e*b^5*k-1 ∣ e*(b*m-1)^5) := by
  have hc := List.all_eq_true.mp ht k (List.mem_range.mpr (by omega))
  simp only [screen,Bool.or_eq_true,decide_eq_true_eq] at hc
  have hsub := Nat.primeFactors_mono hkm (by positivity)
  rw [Nat.primeFactors_pow m (by decide : 5 ≠ 0)] at hsub
  let ps := k.primeFactorsList.dedup.reverse
  have hps : ps.toFinset = k.primeFactors := by
    ext p
    simp [ps,Nat.mem_primeFactorsList hk.ne',Nat.mem_primeFactors,hk.ne']
  have hd : ps.prod ∣ m := by
    have hp : ps.Nodup := by simp [ps,List.nodup_dedup]
    have hprod : (∏ p ∈ k.primeFactors, p) = ps.prod := by
      rw [←hps,List.prod_toFinset _ hp]
      simp
    rw [←hprod]
    exact (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd m)
  obtain ⟨z,hz⟩ := hd
  have hz0 : 0 < z := Nat.pos_of_mul_pos_left (show 0 < ps.prod*z by rw [←hz];exact hm)
  have f : ∀ p : ℕ, p.Prime → p ∣ z → p ∈ ps := by
    intro p hp h
    rw [←List.mem_toFinset,hps,Nat.mem_primeFactors]
    exact ⟨hp,hs p hp (by rw [hz];exact dvd_mul_of_dvd_right h _),hk.ne'⟩
  have H := checkSound hz0 (by rw [←hz];exact hmU) f (hc.resolve_left (not_lt.mpr hkL))
  rw [←hz] at H
  simp only [rejects,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,bne_iff_ne] at H
  simp only [Nat.dvd_iff_mod_eq_zero,not_or]
  exact H.resolve_left (not_or.mpr ⟨not_lt.mpr hmU,not_lt.mpr hmL⟩)

private theorem checked : table 4 128 = true ∧ table 8 1024 = true ∧ table 9 2187 = true ∧ table 16 8192 = true := by
  native_decide

private theorem eliminate {x y e b i : ℕ} (ht : table e b = true)
    (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (he : excess90 x y = e) (hi : i≤2) (hei : upperPart90 (x+i) (y+i)=e)
    (he0 : 0 < e) (hb : 0 < b) (hd : b ∣ e^4) (hd' : e*b^5 ∣ y+i) : False := by
  obtain ⟨k,hk⟩ := hd'
  obtain ⟨m,hm,hkm,hpm⟩ := cofactor93 he0 hb hd (hs i hi) hei hk
  have hk0 : 0 < k := Nat.pos_of_mul_pos_left (show 0 < e*b^5*k by rw [←hk];omega)
  have hm0 : 0 < m := Nat.pos_of_mul_pos_left (show 0 < b*m by rw [←hm];omega)
  have hu := upperSquare91 (by omega) hxy hY (hs 0 (by decide) 2 Nat.prime_two).mpr
  rw [he] at hu
  have hX : x+1 < 7573500*e^3 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow,←pow_mul]
    exact hY.trans_lt hu
  have hK : k ≤ 7573500^2*e^6 / (e*b^5) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [mul_comm k,←hk]
    omega
  have hl := (Nat.pow_le_pow_left hx 2).trans hY
  apply screen93 ht hk0 hm0 (by omega) hK (by omega) (by omega) hkm hpm
  have h := (common91 (x:=x) (by omega : 0 < y)).2
  rw [he] at h
  rw [←hm,←hk]
  by_cases hz : i = 0
  · left
    subst i
    exact h 1 (by decide)
  right
  rw [show y+i-1 = y+(i-1) by omega,show x+i-1 = x+(i-1) by omega]
  exact h (i-1) (by omega)

/-- When a single position carries all the excess, none of the four
    indicated upper powers is possible in the given height range. -/
theorem solo93 {x y e : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (he : excess90 x y = e)
    (hd : ∃ i : ℕ, i≤2 ∧ upperPart90 (x+i) (y+i)=e ∧
      ((e=4 ∧ 2^37∣y+i) ∨ (e=8 ∧ 2^53∣y+i) ∨ (e=9 ∧ 3^37∣y+i) ∨ (e=16 ∧ 2^69∣y+i))) : False := by
  obtain ⟨i,hi,hei,h⟩ := hd
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · exact eliminate checked.1 hx hxy hY hs he hi hei (by decide) (by decide) (by decide) h
  · exact eliminate checked.2.1 hx hxy hY hs he hi hei (by decide) (by decide) (by decide) h
  · exact eliminate checked.2.2.1 hx hxy hY hs he hi hei (by decide) (by decide) (by decide) h
  · exact eliminate checked.2.2.2 hx hxy hY hs he hi hei (by decide) (by decide) (by decide) h

end Stage93
#print axioms Stage93.cofactor93
#print axioms Stage93.screen93
#print axioms Stage93.solo93
