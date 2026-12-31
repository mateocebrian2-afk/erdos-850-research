import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
import PrimeCheck49
import PowSound51
namespace Stage55
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem primeTestSound55 (n r : Nat) (h : Stage49.primeTest n r=true) : n.Prime := by
  unfold Stage49.primeTest at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨h2,hr⟩,hr'⟩,hall⟩
  apply Nat.prime_def_lt.mpr
  refine ⟨h2,?_⟩
  intro k hk hkd
  by_contra hn
  have hk2 : 2≤k := by
    have H := Nat.pos_of_dvd_of_pos hkd (by omega : 0<n)
    omega
  have test (d : Nat) (hd2 : 2≤d) (hdr : d≤r) (hdiv : d∣n) : False := by
    have H := List.all_eq_true.mp hall d (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne] at H
    rcases H with H|H
    · omega
    · exact H (Nat.mod_eq_zero_of_dvd hdiv)
  by_cases hkr : k≤r
  · exact test k hk2 hkr hkd
  · obtain ⟨v,hv⟩ := hkd
    have hv2 : 2≤v := by
      by_contra! h
      interval_cases v <;> simp_all
    have hvr : v≤r := by
      by_contra! h
      have hh := Nat.mul_le_mul (show r+1≤k by omega) (show r+1≤v by omega)
      omega
    exact test v hv2 hvr ⟨k,by rw [hv,mul_comm]⟩

theorem mpow49Correct55 (l x n : Nat) : Stage49.mpow l x n=x^n%l := by
  have h : Stage49.mpow l x n=Stage51.mpow l x n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn : n=0
      · simp [Stage49.mpow,Stage51.mpow,hn]
      · have hh := ih (n/2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
        rw [Stage49.mpow,Stage51.mpow,if_neg hn,if_neg hn,hh]
  rw [h,Stage51.mpowCorrect]

theorem prime_dvd_list55 {p : Nat} (hp : p.Prime) (fs : List Nat)
    (hf : ∀ q∈fs, q.Prime) (hd : p∣fs.prod) : p∈fs := by
  induction fs with
  | nil =>
    simp at hd
    exact False.elim (hp.ne_one hd)
  | cons q qs ih =>
    rw [List.prod_cons] at hd
    have hq := hf q (by simp)
    rcases hp.dvd_mul.mp hd with h|h
    · have he := (Nat.prime_dvd_prime_iff_eq hp hq).mp h
      exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => hf r (by simp [hr])) h))

/-- The arithmetic registry's finite trial divisions and exact modular
    powers certify actual primality and full multiplicative order. -/
theorem primeOrder55 (x : Stage49.PData) (h : Stage49.check x=true) :
    x.l.Prime ∧ 0<x.g ∧ x.g<x.l ∧ orderOf (x.g : ZMod x.l)=x.l-1 := by
  unfold Stage49.check at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hp,hg0⟩,hgl⟩,hf⟩,hprod⟩,hpow⟩,hdiv⟩
  have hl := primeTestSound55 x.l x.r hp
  have hl1 : 1<x.l := hl.one_lt
  letI : Fact x.l.Prime := ⟨hl⟩
  have hf' : ∀ q∈x.fac, q.Prime := by
    intro q hq
    exact primeTestSound55 _ _ (List.all_eq_true.mp hf q hq)
  rw [←List.prod_eq_foldl] at hprod
  refine ⟨hl,hg0,hgl,?_⟩
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
  · rw [mpow49Correct55] at hpow
    have H : ((x.g^(x.l-1):Nat):ZMod x.l)=(1:Nat) := by
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by simpa [Nat.ModEq,Nat.mod_eq_of_lt hl1] using hpow)
    simpa using H
  · intro p hp' hpd
    rw [←hprod] at hpd
    have hm := prime_dvd_list55 hp' x.fac hf' hpd
    have hn := List.all_eq_true.mp hdiv p hm
    simp only [bne_iff_ne] at hn
    rw [mpow49Correct55] at hn
    intro H
    have H' : ((x.g^( (x.l-1)/p):Nat):ZMod x.l)=(1:Nat) := by simpa using H
    have hm' := (ZMod.natCast_eq_natCast_iff _ _ _).mp H'
    exact hn (by simpa [Nat.ModEq,Nat.mod_eq_of_lt hl1] using hm')

/-- Exact full order gives a bounded discrete logarithm for every nonzero
    residue, without trusting a table or assuming a generator by fiat. -/
theorem rootSurjective55 (l g : Nat) [Fact l.Prime]
    (hg : (g:ZMod l)≠0) (ho : orderOf (g:ZMod l)=l-1)
    (x : ZMod l) (hx : x≠0) : ∃ i<l-1, (g:ZMod l)^i=x := by
  let G := Units.mk0 (g:ZMod l) hg
  have hG : orderOf G=l-1 := (orderOf_units (y:=G)).symm.trans ho
  let f : Fin (l-1) → (ZMod l)ˣ := fun i => G^i.val
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.ext
    apply (pow_injOn_Iio_orderOf (x:=G)) (by simpa [hG] using i.isLt) (by simpa [hG] using j.isLt)
    exact h
  have hsurj := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf,by rw [Fintype.card_fin,ZMod.card_units]⟩).2
  obtain ⟨i,hi⟩ := hsurj (Units.mk0 x hx)
  refine ⟨i.val,i.isLt,?_⟩
  simpa [f,G] using congrArg (fun z : (ZMod l)ˣ => (z:ZMod l)) hi

end Stage55
#print axioms Stage55.primeTestSound55
#print axioms Stage55.primeOrder55
#print axioms Stage55.rootSurjective55
