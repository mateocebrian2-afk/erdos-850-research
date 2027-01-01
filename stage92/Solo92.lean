import One91

namespace Stage92
open Stage90 Stage91
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- Removing e^4 from the lower term and e^21 from the upper term
    leaves two cofactors with the same prime divisors. -/
theorem cofactor92 {X Y e k : ℕ} (he : 0 < e)
    (hs : ∀ p : ℕ, p.Prime → (p∣X ↔ p∣Y))
    (hu : upperPart90 X Y = e) (hk : Y = e^21*k) :
    ∃ m : ℕ, X = e^4*m ∧ k ∣ m^5 ∧ ∀ p : ℕ, p.Prime → p∣m → p∣k := by
  have split := split91 X Y
  rw [hu] at split
  have hg : Nat.gcd Y (X^5) = e^20*k := by
    apply Nat.eq_of_mul_eq_mul_left he
    rw [split,hk,←mul_assoc,←pow_succ']
  have hx : e^4 ∣ X := by
    apply (Nat.pow_dvd_pow_iff (by decide : 5 ≠ 0)).mp
    rw [←pow_mul]
    have h : e^20 ∣ Nat.gcd Y (X^5) := ⟨k,hg⟩
    exact h.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨m,hm⟩ := hx
  refine ⟨m,hm,?_,?_⟩
  · have h := Nat.gcd_dvd_right Y (X^5)
    rw [hg,hm,mul_pow,←pow_mul] at h
    exact Nat.dvd_of_mul_dvd_mul_left (by positivity) h
  intro p hp hpm
  have hy : p ∣ Y := (hs p hp).mp (by rw [hm];exact dvd_mul_of_dvd_right hpm _)
  rw [hk] at hy
  rcases hp.dvd_mul.mp hy with h|h
  · have hd : e^20*p ∣ Nat.gcd Y (X^5) := by
      apply Nat.dvd_gcd
      · rw [hk,show e^21=e^20*e by ring]
        exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl _) (hp.dvd_of_dvd_pow h)) _
      rw [hm,mul_pow,←pow_mul]
      exact mul_dvd_mul (dvd_refl _) (hpm.trans (dvd_pow_self _ (by decide : 5 ≠ 0)))
    rw [hg] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (by positivity) hd
  exact h

private def rejects (e k m : ℕ) : Bool :=
  e*m > 7573500 || e^4*m+1 < 2^27 ||
    (e*(e^4*m+1)^5 % (e^21*k+1) != 0 && e*(e^4*m-1)^5 % (e^21*k-1) != 0)

/-- Include one more copy of the current prime or discard it.
    A branch that runs out of fuel fails the check. -/
private def check (e k : ℕ) : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => false
  | _+1, [], m => rejects e k m
  | n+1, p::ps, m =>
    (7573500 < e*m) || (check e k n ps m && check e k n (p::ps) (m*p))

/-- Start with one copy of each prime divisor of k, as k divides m^5. -/
private def screen (e k : ℕ) : Bool :=
  e^21*k+1 < 2^54 || check e k 32 k.primeFactorsList.dedup.reverse (∏ p ∈ k.primeFactors, p)

private def table (e : ℕ) : Bool :=
  (List.range (7573500^2 / e^15 + 1)).all (screen e)

private theorem checked : ([4,5,6,7,8] : List ℕ).all table = true := by native_decide

private theorem checkSound {e k f m z : ℕ} {ps : List ℕ}
    (hz : 0 < z) (hu : e*(m*z) ≤ 7573500)
    (hs : ∀ q : ℕ, q.Prime → q ∣ z → q ∈ ps)
    (hc : check e k f ps m = true) : rejects e k (m*z) = true := by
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
      have hm : e*m ≤ 7573500 :=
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

theorem screen92 {e m k : ℕ} (hr : 4 ≤ e ∧ e ≤ 8) (hk : 0 < k) (hm : 0 < m)
    (hkL : 2^54 ≤ e^21*k+1) (hkU : k ≤ 7573500^2 / e^15)
    (hmL : 2^27 ≤ e^4*m+1) (hmU : e*m ≤ 7573500)
    (hkm : k ∣ m^5) (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ k) :
    ¬ (e^21*k+1 ∣ e*(e^4*m+1)^5 ∨ e^21*k-1 ∣ e*(e^4*m-1)^5) := by
  have ht := List.all_eq_true.mp checked e (by simp; omega)
  have hc := List.all_eq_true.mp ht k (List.mem_range.mpr (by omega))
  simp only [screen,Bool.or_eq_true,decide_eq_true_eq] at hc
  have hsub := Nat.primeFactors_mono hkm (by positivity)
  rw [Nat.primeFactors_pow m (by decide : 5 ≠ 0)] at hsub
  have hd : ∏ p ∈ k.primeFactors, p ∣ m :=
    (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd m)
  obtain ⟨z,hz⟩ := hd
  have hz0 : 0 < z := Nat.pos_of_mul_pos_left
    (show 0 < (∏ p ∈ k.primeFactors, p)*z by rw [←hz];exact hm)
  have f : ∀ p : ℕ, p.Prime → p ∣ z → p ∈ k.primeFactorsList.dedup.reverse := by
    intro p hp h
    rw [List.mem_reverse,List.mem_dedup,Nat.mem_primeFactorsList hk.ne']
    exact ⟨hp,hs p hp (by rw [hz];exact dvd_mul_of_dvd_right h _)⟩
  have H := checkSound hz0 (by rw [←hz];exact hmU) f (hc.resolve_left (not_lt.mpr hkL))
  rw [←hz] at H
  simp only [rejects,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,bne_iff_ne] at H
  simp only [Nat.dvd_iff_mod_eq_zero,not_or]
  exact H.resolve_left (not_or.mpr ⟨not_lt.mpr hmU,not_lt.mpr hmL⟩)

/-- At the slope 21/4, one position cannot carry the whole excess when
    that excess lies between four and eight and the height is above the square. -/
theorem solo92 {x y e : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (he : excess90 x y = e) (hr : 4≤e ∧ e≤8)
    (hd : ∃ i : ℕ, i≤2 ∧ upperPart90 (x+i) (y+i)=e ∧ e^21∣y+i) : False := by
  obtain ⟨i,hi,hei,k,hk⟩ := hd
  have he0 : 0 < e := by omega
  obtain ⟨m,hm,hkm,hpm⟩ := cofactor92 he0 (hs i hi) hei hk
  have hk0 : 0 < k := Nat.pos_of_mul_pos_left (show 0 < e^21*k by rw [←hk];omega)
  have hm0 : 0 < m := Nat.pos_of_mul_pos_left (show 0 < e^4*m by rw [←hm];omega)
  have hu := upperSquare91 (by omega) hxy hY (hs 0 (by decide) 2 Nat.prime_two).mpr
  rw [he] at hu
  have hX : x+1 < 7573500*e^3 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow,←pow_mul]
    exact hY.trans_lt hu
  have hM : e*m ≤ 7573500 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < e^3)
    rw [show e^3*(e*m)=e^4*m by ring, mul_comm (e^3) 7573500]
    omega
  have hK : k ≤ 7573500^2 / e^15 := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < e^6)
    rw [show e^6*(k*e^15)=e^21*k by ring,mul_comm (e^6) (7573500^2)]
    omega
  have hl := (Nat.pow_le_pow_left hx 2).trans hY
  apply screen92 hr hk0 hm0 (by omega) hK (by omega) hM hkm hpm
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

end Stage92
#print axioms Stage92.cofactor92
#print axioms Stage92.screen92
#print axioms Stage92.solo92
