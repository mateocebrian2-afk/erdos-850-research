import Std
namespace Stage61
set_option maxHeartbeats 0

/-- A direct restricted corollary of Bennett (2004), Theorem 1.1.
    This is an explicit literature hypothesis, never an added Lean axiom.
    For t=0,1 its largest permitted m is 2^(t+3)≤16. -/
def BennettSmallGap61 : Prop :=
  ∀ m t A B z k : Nat, 17≤m → t≤1 → 0<z → 3≤k →
    m*(m+2^t)=2^A*3^B*z^k → False

/-- All factors away from 2 and 3 form a kth power.
    The witness need not be coprime to 6, which only strengthens the exclusion. -/
def RoughPower61 (m k : Nat) : Prop :=
  ∃ A B z : Nat, 0<z ∧ m=2^A*3^B*z^k

theorem noPair61 (H : BennettSmallGap61) (m t k : Nat)
    (hm : 17≤m) (ht : t≤1) (hk : 3≤k)
    (h1 : RoughPower61 m k) (h2 : RoughPower61 (m+2^t) k) : False := by
  obtain ⟨A,B,z,hz,hx⟩ := h1
  obtain ⟨C,D,w,hw,hy⟩ := h2
  apply H m t (A+C) (B+D) (z*w) k hm ht (Nat.mul_pos hz hw) hk
  rw [hy,hx,Nat.mul_pow,Nat.pow_add,Nat.pow_add]
  ac_rfl

/-- For every power degree k≥3 at most one of three consecutive
    integers ≥17 can be a kth power after removing powers of 2 and 3. -/
theorem atMostOne61 (H : BennettSmallGap61) (n k : Nat)
    (hn : 17≤n) (hk : 3≤k) :
    ¬(RoughPower61 n k ∧ RoughPower61 (n+1) k) ∧
    ¬(RoughPower61 n k ∧ RoughPower61 (n+2) k) ∧
    ¬(RoughPower61 (n+1) k ∧ RoughPower61 (n+2) k) := by
  refine ⟨?_,?_,?_⟩
  · intro h
    exact noPair61 H n 0 k hn (by decide) hk h.1 (by simpa using h.2)
  · intro h
    exact noPair61 H n 1 k hn (by decide) hk h.1 (by simpa using h.2)
  · intro h
    exact noPair61 H (n+1) 0 k (by omega) (by decide) hk h.1 (by simpa using h.2)

theorem smooth61 (A B k : Nat) : RoughPower61 (2^A*3^B) k := by
  exact ⟨A,B,1,by decide,by simp⟩

/-- A 2,3-smooth member forces each of the other members to have
    primitive rough multiplicity gcd ≤2, i.e. no rough kth power for any k≥3. -/
theorem smoothLeft61 (H : BennettSmallGap61) (A B k : Nat)
    (hn : 17≤2^A*3^B) (hk : 3≤k) :
    ¬ RoughPower61 (2^A*3^B+1) k ∧ ¬ RoughPower61 (2^A*3^B+2) k := by
  have K := atMostOne61 H (2^A*3^B) k hn hk
  exact ⟨fun h => K.1 ⟨smooth61 A B k,h⟩,fun h => K.2.1 ⟨smooth61 A B k,h⟩⟩

/-- Express rough exponents as a finite product; the argument does not
    assume individual factors are primes (the factorization supplies this). -/
def expProduct61 : List (Nat × Nat) → Nat
  | [] => 1
  | (p,e)::xs => p^e * expProduct61 xs

def rootProduct61 (k : Nat) : List (Nat × Nat) → Nat
  | [] => 1
  | (p,e)::xs => p^(e/k)*rootProduct61 k xs

theorem factorPowers61 (xs : List (Nat × Nat)) (k : Nat)
    (h : ∀ pe∈xs, k∣pe.2) : expProduct61 xs=(rootProduct61 k xs)^k := by
  induction xs with
  | nil => simp [expProduct61,rootProduct61]
  | cons pe xs ih =>
    obtain ⟨p,e⟩ := pe
    have he := h (p,e) (by simp)
    have htail : ∀ pe∈xs,k∣pe.2 := by intro pe hp;exact h pe (by simp [hp])
    simp only [expProduct61,rootProduct61,Nat.mul_pow,←Nat.pow_mul]
    rw [Nat.div_mul_cancel he,ih htail]

theorem rootPos61 (xs : List (Nat × Nat)) (k : Nat)
    (h : ∀ pe∈xs, 0<pe.1) : 0<rootProduct61 k xs := by
  induction xs with
  | nil => simp [rootProduct61]
  | cons pe xs ih =>
    obtain ⟨p,e⟩ := pe
    have hp := h (p,e) (by simp)
    have ht : ∀ pe∈xs,0<pe.1 := by intro pe hp;exact h pe (by simp [hp])
    exact Nat.mul_pos (Nat.pow_pos hp) (ih ht)

theorem noCommonExponent61 (H : BennettSmallGap61) (m t k A B C D : Nat)
    (xs ys : List (Nat × Nat)) (hm : 17≤m) (ht : t≤1) (hk : 3≤k)
    (hx : m=2^A*3^B*expProduct61 xs)
    (hy : m+2^t=2^C*3^D*expProduct61 ys)
    (hxpos : ∀ pe∈xs, 0<pe.1) (hypos : ∀ pe∈ys,0<pe.1)
    (hxd : ∀ pe∈xs, k∣pe.2) (hyd : ∀ pe∈ys,k∣pe.2) : False := by
  apply noPair61 H m t k hm ht hk
  · exact ⟨A,B,rootProduct61 k xs,rootPos61 xs k hxpos,by rw [hx,factorPowers61 xs k hxd]⟩
  · exact ⟨C,D,rootProduct61 k ys,rootPos61 ys k hypos,by rw [hy,factorPowers61 ys k hyd]⟩

/-- New uniform inverse/descending restriction: no common divisor k≥3 of
    d and u can occur in the right equation. No orientation is assumed. -/
theorem noCommonDU61 (H : BennettSmallGap61) (p q c d t u k : Nat)
    (hp : 0<p) (hq : 0<q) (hm : 17≤2^c*p^d) (hk : 3≤k)
    (hkd : k∣d) (hku : k∣u) (heq : 2^c*p^d+1=3^t*q^u) : False := by
  apply noPair61 H (2^c*p^d) 0 k hm (by decide) hk
  · refine ⟨c,0,p^(d/k),Nat.pow_pos hp,?_⟩
    rw [Nat.pow_zero,Nat.mul_one,←Nat.pow_mul,Nat.div_mul_cancel hkd]
  · refine ⟨0,t,q^(u/k),Nat.pow_pos hq,?_⟩
    rw [Nat.pow_zero,Nat.one_mul,←Nat.pow_mul,Nat.div_mul_cancel hku]
    exact heq

theorem coprimeDU61 (H : BennettSmallGap61) (p q c d t u : Nat)
    (hp : 5≤p) (hq : 1≤q) (hc : 3≤c) (hd : 1≤d)
    (hu : 3≤u) (huodd : u%2=1) (heq : 2^c*p^d+1=3^t*q^u) :
    d.Coprime u := by
  let k := d.gcd u
  have hg : k∣u := Nat.gcd_dvd_right _ _
  have hkd : k∣d := Nat.gcd_dvd_left _ _
  have hkpos : 0<k := Nat.gcd_pos_of_pos_left u (by omega)
  change k=1
  by_cases hk : k=1
  · exact hk
  · have hk2 : k≠2 := by
      intro h
      rw [h] at hg
      have hh := Nat.mod_eq_zero_of_dvd hg
      omega
    have hk3 : 3≤k := by omega
    have hp' : p≤p^d := by
      simpa using Nat.pow_le_pow_right (by omega : 0<p) hd
    have h2 : 8≤2^c := Nat.pow_le_pow_right (by decide : 0<2) hc
    have hm : 17≤2^c*p^d := by
      have hh := Nat.mul_le_mul h2 hp'
      omega
    exact False.elim (noCommonDU61 H p q c d t u k (by omega) (by omega) hm hk3 hkd hg heq)

#print axioms Stage61.noPair61
#print axioms Stage61.atMostOne61
#print axioms Stage61.noCommonExponent61
#print axioms Stage61.noCommonDU61
#print axioms Stage61.coprimeDU61
end Stage61
