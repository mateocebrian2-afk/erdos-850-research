import AuxEval84
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace Stage84
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-- Only use fields whose multiplicative period divides the current level. -/
theorem auxValid84 {M l : ℕ} (hm : M ∈ [12,24,72,360]) (hl : l ∈ auxFields84 M) :
    l.Prime ∧ 5≤l ∧ l≤360 ∧ l-1 ∣ M := by
  have hall : ([12,24,72,360] : List ℕ).all
      (fun N => (auxFields84 N).all (fun n =>
        decide (n.Prime ∧ 5≤n ∧ n≤360 ∧ n-1 ∣ N))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall M hm) l hl)

private theorem auxPow84 {l M : ℕ} [Fact l.Prime] {x : ZMod l}
    (hx : x≠0) (hl : l-1 ∣ M) (n : ℕ) : x^(n%M)=x^n := by
  obtain ⟨j,hj⟩ := hl
  have H : x^M=1 := by rw [hj,pow_mul,ZMod.pow_card_sub_one_eq_one hx,one_pow]
  calc
    x^(n%M) = x^(n%M+M*(n/M)) := by rw [pow_add,pow_mul,H,one_pow,mul_one]
    _ = x^n := by rw [Nat.mod_add_div]

private theorem auxPosPow84 {l M n : ℕ} [Fact l.Prime] (x : ZMod l)
    (hM : 0<M) (hn : 0<n) (hl : l-1 ∣ M) : x^(n%M+M)=x^n := by
  by_cases hx : x=0
  · rw [hx,zero_pow (by omega : n%M+M≠0),zero_pow hn.ne']
  have H : x^M=1 := by
    obtain ⟨j,hj⟩ := hl
    rw [hj,pow_mul,ZMod.pow_card_sub_one_eq_one hx,one_pow]
  rw [pow_add,H,mul_one,auxPow84 hx hl]

def auxProject84 (M N a m c d u : ℕ) : AuxRow84 :=
  ⟨a%M, m%N, c%M, d%M, u%M⟩

structure AuxInput84 (p q a c d t m : ℕ) : Prop where
  hm : 0<m
  hd : 0<d
  ht : 3≤t
  hq : q.Prime
  hqmin : 360<q
  ha : Nat.Coprime a 6
  hd6 : Nat.Coprime d 6
  he : (t-3)%2=0
  h3 : (t-3)%3≠0
  h8 : (t-3)%8≠6
  hx : 2^a*p^(6*m)+1=3*q
  hy : 2^c*p^d+1=3^t*q^3

/-- Exponent reduction is valid even if the image of p vanishes. The
    nonvanishing of the first factor follows from q being a larger prime. -/
theorem auxTestSound84 {p q a c d t m M l : ℕ}
    (H : AuxInput84 p q a c d t m) (hM : 0<M) (h6 : 6∣M)
    (hl : l.Prime) (hl5 : 5≤l) (hlmax : l≤360) (hdiv : l-1∣M) :
    auxTest84 p M l (auxProject84 M (M/6) a m c d (t-3)) = true := by
  letI : Fact l.Prime := ⟨hl⟩
  have h2 : (2:ZMod l)≠0 := by
    exact_mod_cast (show (↑(2:ℕ):ZMod l)≠0 by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h3 : (3:ZMod l)≠0 := by
    exact_mod_cast (show (↑(3:ℕ):ZMod l)≠0 by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hq : (q:ZMod l)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro hq
    exact (hlmax.trans_lt H.hqmin).ne ((Nat.prime_dvd_prime_iff_eq hl H.hq).mp hq)
  have he : 6*(m%(M/6)) = 6*m%M := by
    conv => rhs; rw [←Nat.mul_div_cancel' h6]
    rw [Nat.mul_mod_mul_left]
  let y := ((2^(a%M)%l)*(p^(6*(m%(M/6))+M)%l)+1)%l
  have hx : (y:ZMod l)=3*q := by
    unfold y
    rw [he,ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,ZMod.natCast_mod,
      ZMod.natCast_mod,Nat.cast_pow,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,
      auxPow84 h2 hdiv,auxPosPow84 _ hM (Nat.mul_pos (by decide : 0<6) H.hm) hdiv]
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      using congrArg (fun n : ℕ => (n:ZMod l)) H.hx
  have hy : (2:ZMod l)^c*p^d+1=3^t*(q:ZMod l)^3 := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      using congrArg (fun n : ℕ => (n:ZMod l)) H.hy
  simp only [auxProject84,auxTest84,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
  refine ⟨?_,?_⟩
  · change y≠0
    intro hy0
    apply mul_ne_zero h3 hq
    rw [←hx,hy0,Nat.cast_zero]
  · change (3^((t-3)%M)%l)*y^3 ≡ (2^(c%M)%l)*(p^(d%M+M)%l)+1 [MOD l]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul,Nat.cast_pow,hx,ZMod.natCast_mod,Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_add,Nat.cast_mul,Nat.cast_one,ZMod.natCast_mod,ZMod.natCast_mod,
      Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,auxPow84 h3 hdiv,auxPow84 h2 hdiv,
      auxPosPow84 _ hM H.hd hdiv,hy,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel H.ht]

private theorem auxCoprime84 {x M : ℕ} (hx : Nat.Coprime x 6) (h6 : 6∣M) :
    x%M%2=1 ∧ x%M%3≠0 := by
  have h2 : ¬2∣x := Nat.prime_two.coprime_iff_not_dvd.mp
    (hx.symm.coprime_dvd_left (by decide))
  have h3 : ¬3∣x := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mp
    (hx.symm.coprime_dvd_left (by decide))
  rw [Nat.mod_mod_of_dvd x (show 2∣M by omega),Nat.mod_mod_of_dvd x (show 3∣M by omega)]
  omega

theorem auxAcceptSound84 {p q a c d t m M : ℕ}
    (H : AuxInput84 p q a c d t m) (hn : M ∈ [12,24,72,360])
    (hM : 0<M) (h6 : 6∣M) :
    auxAccept84 p M (auxProject84 M (M/6) a m c d (t-3)) = true := by
  obtain ⟨ha2,ha3⟩ := auxCoprime84 H.ha h6
  obtain ⟨hd2,hd3⟩ := auxCoprime84 H.hd6 h6
  have hu2 : (t-3)%M%2=0 := (Nat.mod_mod_of_dvd _ (show 2∣M by omega)).trans H.he
  have hu3 : (t-3)%M%3≠0 := by
    rw [Nat.mod_mod_of_dvd _ (show 3∣M by omega)]
    exact H.h3
  have hu8 : M%8≠0 ∨ (t-3)%M%8≠6 := by
    by_cases h : 8∣M
    · right; rw [Nat.mod_mod_of_dvd _ h]; exact H.h8
    · left; exact mt Nat.dvd_iff_mod_eq_zero.mpr h
  simp only [auxAccept84,auxProject84,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    Bool.or_eq_true,List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨ha2,ha3⟩,hd2⟩,hd3⟩,hu2⟩,hu3⟩,hu8⟩,?_⟩
  intro l hl
  obtain ⟨hp,h5,hmax,hdiv⟩ := auxValid84 hn hl
  exact auxTestSound84 H hM h6 hp h5 hmax hdiv

private theorem auxLift84 (x m f : ℕ) (hm : 0<m) (hf : 0<f) :
    ∃ i ∈ List.range f, x%m + m*i = x%(m*f) := by
  refine ⟨x%(m*f)/m,List.mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr ?_),?_⟩
  · rw [mul_comm f m]
    exact Nat.mod_lt _ (Nat.mul_pos hm hf)
  · rw [← Nat.mod_mod_of_dvd x (dvd_mul_right m f), Nat.mod_add_div]

theorem auxStepSound84 {p q a c d t m M N f g : ℕ} {xs : List AuxRow84}
    (H : AuxInput84 p q a c d t m) (hm : 0<M) (hn : 0<N) (hf : 0<f) (hg : 0<g)
    (hdiv : N*g=M*f/6) (h6 : 6∣M*f) (hl : M*f ∈ [12,24,72,360])
    (hi : auxProject84 M N a m c d (t-3) ∈ xs) :
    auxProject84 (M*f) (N*g) a m c d (t-3) ∈ auxStep84 p M N f g xs := by
  obtain ⟨i,hi',ei⟩ := auxLift84 a M f hm hf
  obtain ⟨j,hj,ej⟩ := auxLift84 m N g hn hg
  obtain ⟨k,hk,ek⟩ := auxLift84 (t-3) M f hm hf
  obtain ⟨v,hv,ev⟩ := auxLift84 d M f hm hf
  obtain ⟨w,hw,ew⟩ := auxLift84 c M f hm hf
  refine List.mem_flatMap.mpr ⟨_,hi,List.mem_filter.mpr ⟨?_,?_⟩⟩
  · exact List.mem_flatMap.mpr ⟨i,hi',List.mem_flatMap.mpr ⟨j,hj,
      List.mem_flatMap.mpr ⟨k,hk,List.mem_flatMap.mpr ⟨v,hv,
      List.mem_map.mpr ⟨w,hw,by simp only [auxProject84,ei,ej,ek,ev,ew]⟩⟩⟩⟩⟩
  · rw [hdiv]
    exact auxAcceptSound84 H hl (Nat.mul_pos hm hf) h6

/-- All four successive raw projections of a genuine solution occur
    in the corresponding finite searches. -/
theorem auxRows84 {p q a c d t m : ℕ} (H : AuxInput84 p q a c d t m) :
    auxProject84 360 60 a m c d (t-3) ∈ aux360 p := by
  have h0 : auxProject84 1 1 a m c d (t-3) ∈ [⟨0,0,0,0,0⟩] := by
    simp [auxProject84,Nat.mod_one]
  have h1 := auxStepSound84 H (M:=1) (N:=1) (f:=12) (g:=2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h0
  have h2 := auxStepSound84 H (M:=12) (N:=2) (f:=2) (g:=2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have h3 := auxStepSound84 H (M:=24) (N:=4) (f:=3) (g:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2
  exact auxStepSound84 H (M:=72) (N:=12) (f:=5) (g:=5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h3

theorem noAuxOfEval84 {p q a c d t m : ℕ} (H : AuxInput84 p q a c d t m)
    (hs : primes84.all auxOK84 = true) : p ∉ primes84 := by
  intro hp
  have hnil : aux360 p = [] := List.isEmpty_iff.mp (List.all_eq_true.mp hs p hp)
  have hrow := auxRows84 H
  rw [hnil] at hrow
  exact List.not_mem_nil hrow

/-- No auxiliary prime can itself be the base p. -/
theorem noAux84 {p q a c d t m : ℕ} (hm : 0<m) (hd : 0<d) (ht : 3≤t)
    (hq : q.Prime) (hqmin : 360<q) (ha : Nat.Coprime a 6) (hd6 : Nat.Coprime d 6)
    (he : (t-3)%2=0) (h3 : (t-3)%3≠0) (h8 : (t-3)%8≠6)
    (hx : 2^a*p^(6*m)+1=3*q) (hy : 2^c*p^d+1=3^t*q^3) :
    p ∉ primes84 :=
  noAuxOfEval84 (q:=q) (a:=a) (c:=c) (d:=d) (t:=t) (m:=m)
    ⟨hm,hd,ht,hq,hqmin,ha,hd6,he,h3,h8,hx,hy⟩ auxEval84

end Stage84
#print axioms Stage84.auxValid84
#print axioms Stage84.auxTestSound84
#print axioms Stage84.auxAcceptSound84
#print axioms Stage84.auxStepSound84
#print axioms Stage84.auxRows84
#print axioms Stage84.noAuxOfEval84
#print axioms Stage84.noAux84
