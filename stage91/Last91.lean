import Height91
import Power91
namespace Stage91
open Stage90
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

private def rejects47 (k m : ℕ) : Bool :=
  m < 262144 ||
    (4*(512*m+1)^5 % (2^47*k+1) != 0 && 4*(512*m-1)^5 % (2^47*k-1) != 0)

private def check47 (k : ℕ) : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => false
  | _+1, [], m => rejects47 k m
  | n+1, p::ps, m =>
    (946688 < m) || (check47 k n ps m && check47 k n (p::ps) (m*p))

private def primes47 (k : ℕ) : List ℕ :=
  let ds := (List.range 42).filter (fun d => k % d == 0)
  (ds.filter (fun p => decide p.Prime)) ++ ((ds.map (fun d => k/d)).filter (fun p => 41 < p && decide p.Prime))

private def screen47 (k : ℕ) : Bool :=
  k < 128 || k % 2 == 0 || check47 k 24 (primes47 k) 1


/-- All the odd upper cofactors in the height interval. The even ones
    lift to 2^52 and are already covered by powerFour91. -/
private theorem table47 : (List.range 1670).all screen47 = true := by native_decide

private theorem cofactor47 {X Y k : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (hs : ∀ p : ℕ, p.Prime → (p∣X ↔ p∣Y))
    (hu : upperPart90 X Y = 4) (hk : Y = 2^47*k) (hno : ¬2^52 ∣ Y) :
    ¬2 ∣ k ∧ ∃ m : ℕ, X = 512*m ∧ ∀ p : ℕ, p.Prime → p∣m → p∣k := by
  have hv : (4:ℕ).factorization 2 = 2 := by
    rw [show (4:ℕ) = 2^2 by decide,Nat.factorization_pow]
    simp [Nat.prime_two.factorization_self]
  have hv' := tailPartVal91 hX hY 5 1 2
  have hu' : tailPart91 X Y 5 1 = 4 := by simpa [tailPart91,upperPart90] using hu
  rw [hu',hv] at hv'
  have hy2 : Y.factorization 2 < 52 := by
    by_contra! h
    exact hno ((pow_dvd_pow _ h).trans (Nat.ordProj_dvd Y 2))
  have hk0 : 0 < k := Nat.pos_of_mul_pos_left (show 0 < 2^47*k by rwa [←hk])
  have hyf : Y.factorization 2 = 47 + k.factorization 2 := by
    rw [hk,Nat.factorization_mul (by positivity) hk0.ne',Nat.factorization_pow]
    simp [Nat.prime_two.factorization_self]
  have h9 : X.factorization 2 = 9 := by omega
  have hd := Nat.ordProj_dvd X 2
  rw [h9] at hd
  obtain ⟨m,hm⟩ := hd
  refine ⟨?_,m,hm,?_⟩
  · intro h
    have := Nat.prime_two.factorization_pos_of_dvd hk0.ne' h
    omega
  have hm0 : 0 < m := Nat.pos_of_mul_pos_left (show 0 < 2^9*m by rwa [←hm])
  rw [hm,Nat.factorization_mul (by positivity) hm0.ne',Nat.factorization_pow] at h9
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Nat.prime_two.factorization_self] at h9
  intro p hp hpm
  have hy : p ∣ Y := (hs p hp).mp (by rw [hm];exact dvd_mul_of_dvd_right hpm _)
  rw [hk] at hy
  apply (hp.dvd_mul.mp hy).resolve_left
  intro hh
  have hp2 := ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hh)).resolve_left hp.ne_one
  subst p
  have hl := Nat.prime_two.factorization_pos_of_dvd hm0.ne' hpm
  omega

private theorem primeMem47 {k p : ℕ} (hk : 0 < k) (hhi : k ≤ 1669) (hp : p.Prime)
    (hd : p ∣ k) : p ∈ primes47 k := by
  apply List.mem_append.mpr
  by_cases hs : p ≤ 41
  · left
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
      by simp [Nat.dvd_iff_mod_eq_zero.mp hd]⟩,by simp [hp]⟩
  right
  refine List.mem_filter.mpr ⟨?_, by simp [hp,show 41 < p by omega]⟩
  apply List.mem_map.mpr
  obtain ⟨d,rfl⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_mul_pos_left hk
  have hl := Nat.mul_le_mul_right d (show 42 ≤ p by omega)
  refine ⟨d,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,?_⟩
  · simp
  exact Nat.mul_div_cancel _ hd0

private theorem check47Sound {k f m z : ℕ} {ps : List ℕ}
    (hz : 0 < z) (hu : m*z ≤ 946688)
    (hs : ∀ q : ℕ, q.Prime → q ∣ z → q ∈ ps)
    (hc : check47 k f ps m = true) : rejects47 k (m*z) = true := by
  induction f generalizing m z ps with
  | zero => simp [check47] at hc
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
      simp only [check47,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at hc
      have hh := hc.resolve_left (not_lt.mpr hm)
      by_cases hp : p ∣ z
      · obtain ⟨w,rfl⟩ := hp
        rw [←mul_assoc] at hu ⊢
        exact ih (Nat.pos_of_mul_pos_left hz) hu
          (fun q hq h => hs q hq (dvd_mul_of_dvd_right h p)) hh.2
      · exact ih hz hu (fun q hq h =>
          (List.mem_cons.mp (hs q hq h)).resolve_left (by rintro rfl; contradiction)) hh.1

private theorem screen47Sound {m k : ℕ} (hlo : 128 ≤ k) (hhi : k ≤ 1669) (ho : ¬2 ∣ k)
    (hm : 262144 ≤ m) (hM : m ≤ 946688) (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ k) :
    ¬ (2^47*k+1 ∣ 4*(512*m+1)^5 ∨ 2^47*k-1 ∣ 4*(512*m-1)^5) := by
  have ht := List.all_eq_true.mp table47 k (List.mem_range.mpr (by omega))
  simp only [screen47,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ht
  have hc := ht.resolve_left (not_or.mpr ⟨not_lt.mpr hlo,fun h => ho (Nat.dvd_iff_mod_eq_zero.mpr h)⟩)
  have f : ∀ p : ℕ, p.Prime → p ∣ m → p ∈ primes47 k :=
    fun p hp h => primeMem47 (by omega) hhi hp (hs p hp h)
  have H := check47Sound (by omega : 0 < m) (by rwa [one_mul]) f hc
  simp only [one_mul,rejects47,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,bne_iff_ne] at H
  simp only [Nat.dvd_iff_mod_eq_zero,not_or]
  exact H.resolve_left (not_lt.mpr hm)

/-- A fourfold excess forces an impossible adjacent divisibility
    already at 2^47 in the upper entry. -/
theorem last91 {x y : ℕ} (hx : 2^27 ≤ x+1) (hxy : x<y) (hY : (x+1)^2 ≤ y+1)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (he : excess90 x y = 4)
    (hd : ∃ i : ℕ, i≤2 ∧ upperPart90 (x+i) (y+i)=4 ∧ 2^47∣y+i) : False := by
  obtain ⟨i,hi,hei,k,hk⟩ := hd
  by_cases h52 : 2^52 ∣ y+i
  · exact powerFour91 hx hxy hY hs he ⟨i,hi,hei,h52⟩
  obtain ⟨ho,m,hm,hpm⟩ := cofactor47 (by omega) (by omega) (hs i hi) hei hk h52
  have h := (common91 (x:=x) (by omega : 0 < y)).2
  rw [he] at h
  have hu := growth91 (by omega) hY (by decide : 0 < 4) h (hs 0 (by decide) 2 Nat.prime_two).mpr
  have hX : x+1 < 484704000 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=x+1)
    rw [←pow_two]
    exact hY.trans_lt (hu.trans_eq (by ring))
  have hl := (Nat.pow_le_pow_left hx 2).trans hY
  apply screen47Sound (by omega) (by omega) ho (by omega) (by omega) hpm
  rw [←hm,←hk]
  by_cases hz : i = 0
  · left
    subst i
    exact h 1 (by decide)
  right
  rw [show y+i-1 = y+(i-1) by omega,show x+i-1 = x+(i-1) by omega]
  exact h (i-1) (by omega)

end Stage91
#print axioms Stage91.last91
