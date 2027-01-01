import Local84
import ExEval88

namespace Stage88
open Stage84
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

/-- Each inspected successor of a divisor is out of range, listed,
    or has an explicit proper divisor. -/
private def exAccounted88 (n : ℕ) : Bool :=
  decide (n<5 ∨ 500000<n) || primesEx88.contains n ||
    ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,
    53,59,61,67,71,73,83,89,101,109,127,131,139,163,173,
    199,211] : List ℕ).any (fun d => decide (1<d ∧ d<n ∧ d∣n))

private theorem exAccountedPrime88 {l : ℕ} (hp : l.Prime) (h5 : 5≤l) (hmax : l≤500000)
    (hh : exAccounted88 l = true) : l ∈ primesEx88 := by
  simp only [exAccounted88,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem,
    List.any_eq_true] at hh
  rcases hh with (h|h)|⟨d,_,h1,h2,h3⟩
  · omega
  · exact h
  · rcases hp.eq_one_or_self_of_dvd d h3 with h|h <;> omega

set_option maxHeartbeats 0 in
private theorem exSmallDivisor88 {s : ℕ} (hs : s∣5322240) (hlt : s<2307) :
    exAccounted88 (s+1) = true ∧ exAccounted88 (5322240/s+1) = true := by
  have hall : (List.range 2307).all (fun k =>
    decide (k∣5322240 → exAccounted88 (k+1)=true ∧ exAccounted88 (5322240/k+1)=true)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall s (List.mem_range.mpr hlt)) hs

/-- Every possible characteristic for this period occurs in the
    table. Each divisor pair has a member below 2307. -/
theorem exListed88 {l : ℕ} (hp : l.Prime) (h5 : 5≤l) (hmax : l≤500000)
    (hdiv : l-1 ∣ 5322240) : l ∈ primesEx88 := by
  apply exAccountedPrime88 hp h5 hmax
  by_cases hh : l-1<2307
  · simpa only [Nat.sub_add_cancel (by omega : 1≤l)] using (exSmallDivisor88 hdiv hh).1
  let s := 5322240/(l-1)
  have he : s*(l-1) = 5322240 := Nat.div_mul_cancel hdiv
  have hs : s∣5322240 := ⟨l-1,he.symm⟩
  have hpos : 0<s := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at he
    contradiction
  have hlt : s<2307 := by
    by_contra! h
    have H := Nat.mul_le_mul h (le_of_not_gt hh)
    rw [he] at H
    omega
  have hq : 5322240/s=l-1 := Nat.div_eq_of_eq_mul_right hpos he.symm
  simpa only [hq,Nat.sub_add_cancel (by omega : 1≤l)] using (exSmallDivisor88 hs hlt).2

structure ExInput88 (p q a b c d t u : ℕ) : Prop where
  hao : Odd a
  hna : ¬3 ∣ a
  hb : 6 ∣ b
  hb0 : 0 < b
  hd : Odd d
  ht : ¬3 ∣ t
  hu : 3 ∣ u
  ho : Odd u
  h8 : t ≡ u [MOD 8]
  hbu : b*u < 1890
  hx : 2^a*p^b+1=3*q
  hy : 2^c*p^d+1=3^t*q^u

def exRow88 (M a b c d t u : ℕ) : ExRow88 :=
  ⟨a%M,b%M,c%M,d%M,t%M,u%M⟩

private theorem valid88 {M l : ℕ} (hm : M ∈ [12,36,72,360]) (hl : l ∈ exFields88 M) :
    l.Prime ∧ 5≤l ∧ l-1 ∣ M := by
  have hall : ([12,36,72,360] : List ℕ).all
      (fun N => (exFields88 N).all (fun n =>
        decide (n.Prime ∧ 5≤n ∧ n-1 ∣ N))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall M hm) l hl)

private theorem posPow88 {l M n : ℕ} [Fact l.Prime] (x : ZMod l)
    (hM : 0<M) (hn : 0<n) (hl : l-1 ∣ M) : x^(n%M+M)=x^n := by
  by_cases hx : x=0
  · rw [hx,zero_pow (by omega : n%M+M≠0),zero_pow hn.ne']
  have H : x^M=1 := by
    obtain ⟨j,hj⟩ := hl
    rw [hj,pow_mul,ZMod.pow_card_sub_one_eq_one hx,one_pow]
  rw [pow_add,H,mul_one,modPower84 hx hl]

/-- Test the cleared equalities without requiring p, q to be units. -/
theorem exTestSound88 {p q a b c d t u M l : ℕ}
    (H : ExInput88 p q a b c d t u) (hm : M ∈ [12,36,72,360])
    (hM : 0<M) (hl : l ∈ exFields88 M) :
    exTest88 p M l (exRow88 M a b c d t u) = true := by
  obtain ⟨hprime,h5,hdiv⟩ := valid88 hm hl
  letI : Fact l.Prime := ⟨hprime⟩
  have h2 : (2:ZMod l)≠0 := by exact_mod_cast small84 (by decide : 0<2) (by omega : 2<l)
  have h3 : (3:ZMod l)≠0 := by exact_mod_cast small84 (by decide : 0<3) (by omega : 3<l)
  have hx : (2:ZMod l)^a*p^b+1=3*q := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      using congrArg (fun n : ℕ => (n:ZMod l)) H.hx
  have hy : (2:ZMod l)^c*p^d+1=3^t*(q:ZMod l)^u := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      using congrArg (fun n : ℕ => (n:ZMod l)) H.hy
  have hd0 : 0<d := by have := Nat.odd_iff.mp H.hd; omega
  have hu0 : 0<u := by have := Nat.odd_iff.mp H.ho; omega
  simp only [exRow88,exTest88,beq_iff_eq]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp only [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,
    Nat.cast_one,modPower84 h3 hdiv,modPower84 h2 hdiv,
    posPow88 _ hM H.hb0 hdiv,posPow88 _ hM hd0 hdiv,posPow88 _ hM hu0 hdiv,hx,hy]
  ring

private theorem liftMem88 (x M f : ℕ) (hM : 0<M) (hf : 0<f) :
    x%(M*f) ∈ exLift88 (x%M) M f := by
  refine List.mem_map.mpr ⟨x%(M*f)/M,List.mem_range.mpr ((Nat.div_lt_iff_lt_mul hM).mpr ?_),?_⟩
  · rw [mul_comm f M]
    exact Nat.mod_lt _ (Nat.mul_pos hM hf)
  · rw [← Nat.mod_mod_of_dvd x (dvd_mul_right M f), Nat.mod_add_div]

private theorem exPos88 (b M : ℕ) (hb : 0<b) :
    (if b%M=0 then M else b%M) ≤ b := by
  split
  · rename_i h
    exact Nat.le_of_dvd hb (Nat.dvd_iff_mod_eq_zero.mpr h)
  · exact Nat.mod_le _ _

theorem exStepSound88 {p q a b c d t u M f : ℕ} {xs : List ExRow88}
    (H : ExInput88 p q a b c d t u) (hM : 0<M) (hf : 0<f)
    (h6 : 6 ∣ M*f) (hm : M*f ∈ [12,36,72,360])
    (hi : exRow88 M a b c d t u ∈ xs) :
    exRow88 (M*f) a b c d t u ∈ exStep88 p M f xs := by
  refine List.mem_flatMap.mpr ⟨_,hi,List.mem_filter.mpr ⟨?_,?_⟩⟩
  · have h2 : 2 ∣ M*f := by omega
    have h3 : 3 ∣ M*f := by omega
    have hu6 : u%6=3 := by
      have := Nat.odd_iff.mp H.ho
      have := H.hu
      omega
    have h8 : t%(M*f)%(Nat.gcd (M*f) 8) = u%(M*f)%(Nat.gcd (M*f) 8) := by
      rw [Nat.mod_mod_of_dvd t (Nat.gcd_dvd_left _ 8),Nat.mod_mod_of_dvd u (Nat.gcd_dvd_left _ 8)]
      exact H.h8.of_dvd (Nat.gcd_dvd_right _ 8)
    have hbu := (Nat.mul_le_mul (exPos88 b (M*f) H.hb0) (Nat.mod_le u (M*f))).trans_lt H.hbu
    refine List.mem_flatMap.mpr ⟨b%(M*f),List.mem_filter.mpr ⟨liftMem88 b M f hM hf,?_⟩,?_⟩
    · simpa only [beq_iff_eq,Nat.mod_mod_of_dvd b h6] using Nat.mod_eq_zero_of_dvd H.hb
    refine List.mem_flatMap.mpr ⟨u%(M*f),List.mem_filter.mpr ⟨liftMem88 u M f hM hf,?_⟩,?_⟩
    · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Nat.mod_mod_of_dvd u h6]
      exact ⟨hu6,hbu⟩
    refine List.mem_flatMap.mpr ⟨a%(M*f),List.mem_filter.mpr ⟨liftMem88 a M f hM hf,?_⟩,?_⟩
    · simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Nat.mod_mod_of_dvd a h2,
        Nat.mod_mod_of_dvd a h3]
      exact ⟨Nat.odd_iff.mp H.hao, mt Nat.dvd_iff_mod_eq_zero.mpr H.hna⟩
    refine List.mem_flatMap.mpr ⟨t%(M*f),List.mem_filter.mpr ⟨liftMem88 t M f hM hf,?_⟩,?_⟩
    · simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Nat.mod_mod_of_dvd t h3]
      exact ⟨mt Nat.dvd_iff_mod_eq_zero.mpr H.ht,h8⟩
    refine List.mem_flatMap.mpr ⟨d%(M*f),List.mem_filter.mpr ⟨liftMem88 d M f hM hf,?_⟩,?_⟩
    · simpa only [beq_iff_eq,Nat.mod_mod_of_dvd d h2] using Nat.odd_iff.mp H.hd
    exact List.mem_map.mpr ⟨_,liftMem88 c M f hM hf,rfl⟩
  · exact List.all_eq_true.mpr fun _ hl => exTestSound88 H hm (Nat.mul_pos hM hf) hl

theorem exAvoid88 {p q a b c d t u : ℕ}
    (H : ExInput88 p q a b c d t u) (hs : exCheck88 = true) : p ∉ primesEx88 := by
  have h0 : exRow88 1 a b c d t u ∈ [⟨0,0,0,0,0,0⟩] := by simp [exRow88,Nat.mod_one]
  have h1 := exStepSound88 H (M:=1) (f:=12)
    (by decide) (by decide) (by decide) (by decide) h0
  have h2 := exStepSound88 H (M:=12) (f:=3)
    (by decide) (by decide) (by decide) (by decide) h1
  have h3 := exStepSound88 H (M:=36) (f:=2)
    (by decide) (by decide) (by decide) (by decide) h2
  have h4 : exRow88 360 a b c d t u ∈ ex360 p :=
    exStepSound88 H (M:=72) (f:=5)
      (by decide) (by decide) (by decide) (by decide) h3
  intro hp
  have he : ex360 p = [] := List.isEmpty_iff.mp (List.all_eq_true.mp hs p hp)
  rw [he] at h4
  exact List.not_mem_nil h4

/-- All 107 auxiliary characteristics can be treated as unit cases.
    Only the first equation and p ≥ 7 are needed for the size of q. -/
theorem exUnits88 {p q a b c d t u : ℕ} (H : ExInput88 p q a b c d t u)
    (hp : p.Prime) (h5 : 5 ≤ p) (ha : 5 ≤ a) (hs : exCheck88 = true) :
    ∀ l : ℕ, l.Prime → 5≤l → l≤500000 → l-1∣5322240 → p≠l ∧ q≠l := by
  have havoid := exAvoid88 H hs
  have hp7 : 7≤p := by
    have hnot5 : p≠5 := fun h => havoid (h ▸ (by decide : 5 ∈ primesEx88))
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega
  have hqmin : 500000<q := by
    have hl := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) ha)
      ((Nat.pow_le_pow_left hp7 6).trans (Nat.pow_le_pow_right hp.pos (Nat.le_of_dvd H.hb0 H.hb)))
    have := H.hx
    omega
  intro l hl hl5 hlmax hdiv
  refine ⟨?_,by omega⟩
  rintro rfl
  exact havoid (exListed88 hl hl5 hlmax hdiv)

theorem exceptions88 {p q a b c d t u : ℕ}
    (hp : p.Prime) (_hq : q.Prime) (h5 : 5 ≤ p) (_h17 : 2^17 < q)
    (ha : 5 ≤ a) (hao : Odd a) (hna : ¬3 ∣ a) (hb : 6 ∣ b) (hb0 : 0 < b)
    (hd : Odd d) (ht : ¬3 ∣ t) (hu : 3 ∣ u) (ho : Odd u) (h8 : t ≡ u [MOD 8])
    (hbu : b*u < 1890) (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    ∀ l : ℕ, l.Prime → 5≤l → l≤500000 → l-1∣5322240 → p≠l ∧ q≠l :=
  exUnits88 (p:=p) (q:=q) (a:=a) (b:=b) (c:=c) (d:=d) (t:=t) (u:=u)
    ⟨hao,hna,hb,hb0,hd,ht,hu,ho,h8,hbu,hx,hy⟩ hp h5 ha exEval88

end Stage88
#print axioms Stage88.exUnits88
#print axioms Stage88.exceptions88
