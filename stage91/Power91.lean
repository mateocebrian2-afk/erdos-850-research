import Cut91

namespace Stage91
open Stage90
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- At the slope 26/5, separate the known powers of the multiplier.
    Any prime left in the lower cofactor must be present in the upper one. -/
private theorem cofactor26 {X Y e k : ℕ} (he : 0 < e)
    (hs : ∀ p : ℕ, p.Prime → (p∣X ↔ p∣Y))
    (hu : upperPart90 X Y = e) (hk : Y = e^26*k) :
    ∃ m : ℕ, X = e^5*m ∧ ∀ p : ℕ, p.Prime → p∣m → p∣k := by
  have split := split91 X Y
  rw [hu] at split
  have hg : Nat.gcd Y (X^5) = e^25*k := by
    apply Nat.eq_of_mul_eq_mul_left he
    rw [split,hk,←mul_assoc,←pow_succ']
  have hx : e^5 ∣ X := by
    apply (Nat.pow_dvd_pow_iff (by decide : 5 ≠ 0)).mp
    rw [←pow_mul]
    have h : e^25 ∣ Nat.gcd Y (X^5) := ⟨k,hg⟩
    exact h.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨m,hm⟩ := hx
  refine ⟨m,hm,?_⟩
  intro p hp hpm
  have hy : p ∣ Y := (hs p hp).mp (by rw [hm];exact dvd_mul_of_dvd_right hpm _)
  rw [hk] at hy
  rcases hp.dvd_mul.mp hy with h|h
  · have hd : e^25*p ∣ Nat.gcd Y (X^5) := by
      apply Nat.dvd_gcd
      · rw [hk,show e^26=e^25*e by ring]
        exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl _) (hp.dvd_of_dvd_pow h)) _
      rw [hm,mul_pow,←pow_mul]
      exact mul_dvd_mul (dvd_refl _) (hpm.trans (dvd_pow_self _ (by decide : 5 ≠ 0)))
    rw [hg] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (by positivity) hd
  exact h

private def rejects26 (e k m : ℕ) : Bool :=
  e*(e^5*m+1)^5 % (e^26*k+1) != 0 && e*(e^5*m-1)^5 % (e^26*k-1) != 0

/-- Recursion either drops a prime or uses one copy of it.
    No unvisited branch is accepted on exhaustion of fuel. -/
private def check26 (e k : ℕ) : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => false
  | _+1, [], m => rejects26 e k m
  | n+1, p::ps, m =>
    (946688 < m) || (check26 e k n ps m && check26 e k n (p::ps) (m*p))

private def primes26 (k : ℕ) : List ℕ :=
  (List.range (k+1)).filter (fun p => k % p == 0 && decide p.Prime)

private def screen26 (e k : ℕ) : Bool :=
  k == 0 || check26 e k 32 (primes26 k) 1

set_option maxHeartbeats 12000000 in
private theorem tableFour : (List.range 209).all (screen26 4) = true := by decide +kernel

private theorem tableFive : (List.range 3).all (screen26 5) = true := by decide +kernel

private theorem check26Sound {e k f m z : ℕ} {ps : List ℕ}
    (hz : 0 < z) (hu : m*z ≤ 946688)
    (hs : ∀ q : ℕ, q.Prime → q ∣ z → q ∈ ps)
    (hc : check26 e k f ps m = true) : rejects26 e k (m*z) = true := by
  induction f generalizing m z ps with
  | zero => simp [check26] at hc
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
      have hm : m ≤ 946688 := (Nat.le_mul_of_pos_right _ hz).trans hu
      simp only [check26,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at hc
      have hh := hc.resolve_left (not_lt.mpr hm)
      by_cases hp : p ∣ z
      · obtain ⟨w,rfl⟩ := hp
        rw [←mul_assoc] at hu ⊢
        exact ih (Nat.pos_of_mul_pos_left hz) hu
          (fun q hq h => hs q hq (dvd_mul_of_dvd_right h p)) hh.2
      · exact ih hz hu (fun q hq h =>
          (List.mem_cons.mp (hs q hq h)).resolve_left (by rintro rfl; contradiction)) hh.1

private theorem screen26Sound {e m k : ℕ} (hlo : 0 < k) (hm : 0 < m) (hM : m ≤ 946688)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ k) (ht : screen26 e k = true) :
    ¬ (e^26*k+1 ∣ e*(e^5*m+1)^5 ∨ e^26*k-1 ∣ e*(e^5*m-1)^5) := by
  simp only [screen26,Bool.or_eq_true,beq_iff_eq] at ht
  have hc := ht.resolve_left hlo.ne'
  have f : ∀ p : ℕ, p.Prime → p ∣ m → p ∈ primes26 k := by
    intro p hp h
    have d := hs p hp h
    have l := Nat.le_of_dvd hlo d
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
      by simp [Nat.dvd_iff_mod_eq_zero.mp d,hp]⟩
  have H := check26Sound hm (by rwa [one_mul]) f hc
  simp only [one_mul,rejects26,Bool.and_eq_true,bne_iff_ne] at H
  simp only [Nat.dvd_iff_mod_eq_zero,not_or]
  exact H

/-- Eliminate both possible multipliers without a large lower bound on x. -/
theorem power26Pos91 {x y e : ℕ} (hx : 0 < x) (hxy : x < y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (h45 : e=4 ∨ e=5) (he : excess90 x y = e)
    (hd : ∃ i : ℕ, i≤2 ∧ upperPart90 (x+i) (y+i)=e ∧ e^26∣y+i) : False := by
  obtain ⟨i,hi,hei,k,hk⟩ := hd
  obtain ⟨m,hm,hpm⟩ := cofactor26 (by omega) (hs i hi) hei hk
  have hlo : 0 < k := Nat.pos_of_mul_pos_left (show 0 < e^26*k by rw [←hk];omega)
  have hm0 : 0 < m := Nat.pos_of_mul_pos_left (show 0 < e^5*m by rw [←hm];omega)
  have hu := squareGrowth91 hx hxy hY
  rw [he] at hu
  have hX : x+1 < 15147000*e^3 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow,←pow_mul]
    exact hY.trans_lt hu
  have hM : m ≤ 946688 := by rcases h45 with rfl|rfl <;> omega
  have ht : screen26 e k = true := by
    rcases h45 with rfl|rfl
    · exact List.all_eq_true.mp tableFour k (List.mem_range.mpr (by omega))
    exact List.all_eq_true.mp tableFive k (List.mem_range.mpr (by omega))
  apply screen26Sound hlo hm0 hM hpm ht
  have h := (common91 (x:=x) (hx.trans hxy)).2
  rw [he] at h
  rw [←hm,←hk]
  by_cases hz : i = 0
  · left
    subst i
    exact h 1 (by decide)
  right
  rw [show y+i-1 = y+(i-1) by omega,show x+i-1 = x+(i-1) by omega]
  exact h (i-1) (by omega)

theorem powerFour91 {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (he : excess90 x y = 4)
    (hd : ∃ i : ℕ, i≤2 ∧ upperPart90 (x+i) (y+i)=4 ∧ 2^52∣y+i) : False :=
  power26Pos91 (by omega) hxy hY hs (Or.inl rfl) he hd

theorem powerFive91 {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (he : excess90 x y = 5)
    (hd : ∃ i : ℕ, i≤2 ∧ upperPart90 (x+i) (y+i)=5 ∧ 5^26∣y+i) : False :=
  power26Pos91 (by omega) hxy hY hs (Or.inr rfl) he hd

end Stage91
#print axioms Stage91.power26Pos91
#print axioms Stage91.powerFour91
#print axioms Stage91.powerFive91
