import KernelThree109
import Mathlib.Tactic.Linarith

/-! Correctness of the short trial division used to prepare a row. -/
namespace Stage109
set_option maxHeartbeats 1500000

private theorem largeFactor {n t : ℕ} (hn : 1<n) (hm : t≤n.minFac)
    (hs : n<t*t) : n=n.minFac := by
  by_cases hp : n.Prime
  · exact hp.minFac_eq.symm
  have hh := Nat.minFac_sq_le_self (by omega : 0<n) hp
  rw [pow_two] at hh
  exact False.elim (Nat.not_lt_of_ge ((Nat.mul_le_mul hm hm).trans hh) hs)

private theorem firstEq {n k t : ℕ} (hn : 1<n) (ht : 2≤t) (hm : t≤n.minFac)
    (hs : n<(t+k)*(t+k)) : firstThree109 n k t=n.minFac := by
  induction k generalizing t with
  | zero =>
    exact largeFactor hn hm (by simpa using hs)
  | succ k ih =>
    change (if Nat.ble n (t*t-1) then n else
      if n%t == 0 then t else firstThree109 n k (t+1)) = n.minFac
    by_cases h : n<t*t
    · rw [if_pos (Nat.ble_eq.mpr (by omega))]
      exact largeFactor hn hm h
    rw [if_neg (by rw [Nat.ble_eq];omega)]
    by_cases h' : n%t == 0
    · rw [if_pos h']
      exact le_antisymm hm (Nat.minFac_le_of_dvd ht (Nat.dvd_of_mod_eq_zero (by simpa using h')))
    rw [if_neg h']
    apply ih (by omega)
    · have hne : t≠n.minFac := by
        rintro rfl
        exact h' (by simp [Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)])
      omega
    rwa [show t+1+k=t+k.succ by omega]

private theorem factorsLength (k n : ℕ) : (factorsThree109 k n).length≤k := by
  induction k generalizing n with
  | zero => simp [factorsThree109]
  | succ k ih =>
    rw [factorsThree109]
    split
    · simp
    simp only [List.length_cons]
    exact Nat.succ_le_succ (ih _)

private theorem factorsMem {k n p : ℕ} (hp : p.Prime) (hn : 0<n) (h : n<3538)
    (hs : n<2^k) (hd : p∣n) : p∈factorsThree109 k n := by
  induction k generalizing n with
  | zero => simp at hs;omega
  | succ k ih =>
    have hn' := hp.one_lt.trans_le (Nat.le_of_dvd hn hd)
    have hq := Nat.minFac_prime hn'.ne'
    have hq2 := hq.two_le
    have he := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    have hx := Nat.mul_le_mul_right (n/n.minFac) hq2
    rw [factorsThree109,if_neg (by simp [hn'.ne'])]
    dsimp only
    rw [firstEq hn' (by decide) hq2 (by omega)]
    apply List.mem_cons.mpr
    rw [←he] at hd
    rcases hp.dvd_mul.mp hd with hd|hd
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
    right
    rw [pow_succ] at hs
    have hz : n/n.minFac ≠ 0 := by
      intro hh
      rw [hh,mul_zero] at he
      omega
    exact ih (by omega) (by omega) (by omega) hd

private theorem strip (l r : List ℕ) :
    (List.eraseDupsBy.loop (· == ·) l r).length ≤ l.length + r.length ∧
    ∀ p : ℕ, p∈l ∨ p∈r → p∈List.eraseDupsBy.loop (· == ·) l r := by
  induction l generalizing r with
  | nil => simp [List.eraseDupsBy.loop]
  | cons a l ih =>
    rw [List.eraseDupsBy.loop,List.length_cons]
    cases h : r.any (a == ·) with
    | true =>
      obtain ⟨hl,hm⟩ := ih r
      refine ⟨by dsimp only;omega,?_⟩
      intro p hp
      apply hm
      obtain ⟨u,hu,heu⟩ := List.any_eq_true.mp h
      have ha := eq_of_beq heu
      rcases hp with hp|hp
      · rcases List.mem_cons.mp hp with rfl|hp
        · exact Or.inr (ha.symm ▸ hu)
        exact Or.inl hp
      exact Or.inr hp
    | false =>
      obtain ⟨hl,hm⟩ := ih (a::r)
      rw [List.length_cons] at hl
      refine ⟨by dsimp only;omega,?_⟩
      intro p hp
      apply hm
      simp only [List.mem_cons] at *
      tauto

theorem supportThree109 {m : ℕ} (hm : 10≤m) (hb : m<3538) :
    let ps := ((factorsThree109 12 (m-1)).eraseDups).reverse
    ps.length≤12 ∧ ∀ p : ℕ, p.Prime → p∣m-1 → p∈ps := by
  obtain ⟨hl,hs⟩ := strip (factorsThree109 12 (m-1)) []
  dsimp only
  rw [List.length_reverse]
  refine ⟨hl.trans (factorsLength _ _),?_⟩
  intro p hp hd
  rw [List.mem_reverse]
  exact hs p (Or.inl (factorsMem hp (by omega) (by omega) (by omega) hd))

end Stage109
