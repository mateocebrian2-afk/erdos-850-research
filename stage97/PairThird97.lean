import PairFirst97

namespace Stage97
open Stage95 Stage96
set_option maxHeartbeats 1500000

private theorem val {a b : ℕ} (ha : 0<a) (hb : 0<b) (p : ℕ) :
    (part95 a b 1).factorization p = a.factorization p - b.factorization p := by
  unfold part95
  rw [pow_one,Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd ha.ne' hb.ne',Finsupp.tsub_apply,Finsupp.inf_apply]
  omega

private theorem residue {a b w : ℕ} (ha : 0<a) (hb : 0<b)
    (hw : represents96 a b w) (h : w=1 ∨ w=2) :
    (part95 a b 1)%3 = 0 ∨
    (part95 a b 1)%3 = (if w=2 ∧ 2∣part95 a b 1 then 2 else 1) := by
  obtain ⟨t,ht⟩ := hw
  have ht0 : t≠0 := by intro e; rw [e] at ht; simp [ha.ne',hb.ne'] at ht
  have hpar (p : ℕ) :
      a.factorization p + b.factorization p =
        2*t.factorization p + w.factorization p := by
    have H := congrArg (fun z : ℕ => z.factorization p) ht
    dsimp only at H
    rw [Nat.factorization_mul (by positivity) (by omega),Nat.factorization_pow,
      Nat.factorization_mul ha.ne' hb.ne',Finsupp.add_apply,Finsupp.add_apply,
      Finsupp.smul_apply,smul_eq_mul] at H
    exact H.symm
  obtain ⟨v,u,hv,hu,eq,hs⟩ := Nat.sq_mul_squarefree_of_pos (partPos95 ha b 1)
  have ex (p : ℕ) : a.factorization p - b.factorization p =
      2*u.factorization p + v.factorization p := by
    rw [←val ha hb,←eq,Nat.factorization_mul (by positivity) hv.ne',
      Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  have sub : v.primeFactors ⊆ w.primeFactors := by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    have h1 := Nat.factorization_eq_one_of_squarefree hs pr (Nat.dvd_of_mem_primeFactors hp)
    refine Nat.mem_primeFactors.mpr ⟨pr,?_,by omega⟩
    apply Nat.dvd_of_factorization_pos
    have hh := ex p
    have := hpar p
    omega
  have d := (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd w)
  have dv : v ∣ w := by simpa only [id_eq,Nat.prod_primeFactors_of_squarefree hs] using d
  have ev : v = (if w=2 ∧ 2∣part95 a b 1 then 2 else 1) := by
    split
    next hc =>
      have hw2 := hc.1
      have hh := hpar 2
      rw [hw2,Nat.prime_two.factorization_self] at hh
      have h2 := (Nat.prime_two.pow_dvd_iff_le_factorization (partPos95 ha b 1).ne').mp
        (show 2^1∣part95 a b 1 by rw [pow_one]; exact hc.2)
      rw [val ha hb] at h2
      rw [hw2] at dv
      rcases (Nat.dvd_prime Nat.prime_two).mp dv with e|e
      · have hh' := ex 2
        rw [e,Nat.factorization_one,Finsupp.zero_apply] at hh'
        omega
      exact e
    next hc =>
      rcases h with rfl|rfl
      · exact Nat.eq_one_of_dvd_one dv
      rcases (Nat.dvd_prime Nat.prime_two).mp dv with e|e
      · exact e
      exact (hc ⟨rfl,by rw [←eq,e]; exact dvd_mul_left _ _⟩).elim
  rw [←ev,←eq]
  have tab : ∀ i j : Fin 3, (i.val^2*j.val)%3=0 ∨ (i.val^2*j.val)%3=j.val := by decide
  have H := ((Nat.mod_modEq u 3).pow 2).mul (Nat.mod_modEq v 3)
  have hle := Nat.le_of_dvd (show 0<w by omega) dv
  have H' := tab ⟨u%3,by omega⟩ ⟨v%3,by omega⟩
  dsimp only at H'
  unfold Nat.ModEq at H
  omega

private theorem localEq {x y i j : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=upperRad95 y) (he : 2∣x)
    (hij : (i=0 ∧ j=2) ∨ (i=2 ∧ j=0)) :
    2*part95 (y+i) (x+i) 1 * part95 (x+1) (y+1) 1 * part95 (x+j) (y+j) 1 =
    2*part95 (x+i) (y+i) 1 * part95 (x+1) (y+1) 1 * part95 (x+j) (y+j) 1 +
      (x+1)*(x+j) := by
  have hh := scaleEq96 hx hxy (m:=1) (by simpa using hm)
  rw [scale96,edge96,Nat.gcd_eq_right he,show reducedStep96 x y 1=1 by simp [reducedStep96],
    one_mul] at hh
  have hD : tail95 x y 1 = part95 (x+i) (y+i) 1 * part95 (x+1) (y+1) 1 *
      part95 (x+j) (y+j) 1 := by
    unfold tail95
    rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [Nat.add_zero]
    ring
  have hP : block95 x = (x+i)*(x+1)*(x+j) := by
    unfold block95
    rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring
  rw [hD,hP] at hh
  have he' : (x+i)*part95 (y+i) (x+i) 1 =
      (x+i)*part95 (x+i) (y+i) 1 + (y-x)*part95 (x+i) (y+i) 1 := by
    apply Nat.mul_right_cancel (Nat.gcd_pos_of_pos_left (y+i) (show 0<x+i by omega))
    unfold part95
    rw [add_mul _ _ (Nat.gcd (x+i) (y+i)),mul_assoc,mul_assoc (x+i) _ _,mul_assoc (y-x),pow_one,pow_one,
      Nat.gcd_comm (y+i),Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),
      Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
    rw [←add_mul,show x+i+(y-x)=y+i by omega,mul_comm]
  apply Nat.mul_left_cancel (show 0<x+i by omega)
  calc
    _ = 2*((x+i)*part95 (y+i) (x+i) 1)*part95 (x+1) (y+1) 1*part95 (x+j) (y+j) 1 := by ring
    _ = _ := by
      rw [he',mul_add,add_mul,add_mul]
      rw [show 2*((y-x)*part95 (x+i) (y+i) 1)*part95 (x+1) (y+1) 1*part95 (x+j) (y+j) 1 =
        2*(part95 (x+i) (y+i) 1 * part95 (x+1) (y+1) 1 * part95 (x+j) (y+j) 1)*(y-x)
        by ring,hh]
      ring

private theorem tab {u v n d : ℕ}
    (hu : u%3=0 ∨ u%3=1) (hn : n%3=0 ∨ n%3=2) (hd : d%3=0 ∨ d%3=1)
    (hc : 3∣n ∨ 3∣d) (he : 2*n*v*u ≡ 2*d*v*u+2 [MOD 3]) :
    v%3=2 := by
  have H : ∀ a b c e : Fin 3, (a.val=0 ∨ a.val=1) → (c.val=0 ∨ c.val=2) →
      (e.val=0 ∨ e.val=1) → (c.val=0 ∨ e.val=0) →
      (2*c.val*b.val*a.val)%3=(2*e.val*b.val*a.val+2)%3 → b.val=2 := by decide
  have h1 := Nat.mod_modEq n 3
  have h2 := Nat.mod_modEq d 3
  have h3 := Nat.mod_modEq v 3
  have h4 := Nat.mod_modEq u 3
  exact H ⟨u%3,by omega⟩ ⟨v%3,by omega⟩ ⟨n%3,by omega⟩ ⟨d%3,by omega⟩ hu hn hd
    (by dsimp; omega) ((((h1.mul_left 2).mul h3).mul h4).trans
      (he.trans ((((h2.mul_left 2).mul h3).mul h4).add_right 2).symm))

private theorem factorTwo {u : ℕ} (h : u%3=2) :
    ∃ p : ℕ, p.Prime ∧ p∣u ∧ p%3=2 := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show u≠1 by omega)
    by_cases h3 : p%3=2
    · exact ⟨p,hp,hd,h3⟩
    obtain ⟨v,hv⟩ := hd
    have hu : v<u := by
      have hh := Nat.mul_le_mul_right v hp.two_le
      have hv' : 0<v := Nat.pos_of_mul_pos_left (hv ▸ (show 0<u by omega) : 0<p*v)
      omega
    have he : ¬3∣p := by
      intro hq
      have := hq.trans (show p∣u from ⟨v,hv⟩)
      omega
    have h1 : p%3=1 := by omega
    rw [hv,Nat.mul_mod,h1,one_mul,Nat.mod_mod] at h
    obtain ⟨q,hq,hqv,hqq⟩ := ih v hu h
    exact ⟨q,hq,hqv.trans (by rw [hv]; exact dvd_mul_left _ _),hqq⟩

private theorem descent {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (h : part95 a b 1 % 3=2) :
    ∃ p : ℕ, p.Prime ∧ p%3=2 ∧ b.factorization p < a.factorization p ∧
      (a*b).factorization p%2 = 1 := by
  obtain ⟨w,t,hw,ht,e,hs⟩ := Nat.sq_mul_squarefree_of_pos (partPos95 ha b 1)
  have he : w%3=2 := by
    have H : ∀ i j : Fin 3, (i.val^2*j.val)%3=2 → j.val=2 := by decide
    have em := ((Nat.mod_modEq t 3).pow 2).mul (Nat.mod_modEq w 3)
    rw [e] at em
    exact H ⟨t%3,by omega⟩ ⟨w%3,by omega⟩ (em.trans
      (show part95 a b 1 ≡ 2 [MOD 3] from h))
  obtain ⟨p,hp,hd,h3⟩ := factorTwo he
  have hn := Nat.factorization_eq_one_of_squarefree hs hp hd
  have hv : (part95 a b 1).factorization p % 2 = 1 := by
    rw [←e,Nat.factorization_mul (by positivity) hw.ne',Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hn]
    omega
  rw [val ha hb] at hv
  refine ⟨p,hp,h3,by omega,?_⟩
  rw [Nat.factorization_mul ha.ne' hb.ne',Finsupp.add_apply]
  omega

/-- At multiplier one, consider the two endpoint classes 2 and 1.
If the former has an even reduced numerator and 3 changes there,
then a prime congruent to 2 mod 3 has an odd drop in the center.
No bound on the number of primes is required. -/
theorem thirdDrop97 {x y i j : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=upperRad95 y)
    (hij : (i=0 ∧ j=2) ∨ (i=2 ∧ j=0))
    (hi : represents96 (x+i) (y+i) 2) (hj : represents96 (x+j) (y+j) 1)
    (he : 2∣part95 (y+i) (x+i) 1)
    (hc : (x+i).factorization 3 ≠ (y+i).factorization 3) :
    part95 (x+1) (y+1) 1%3=2 ∧
    ∃ p : ℕ, p.Prime ∧ p%3=2 ∧ (y+1).factorization p < (x+1).factorization p ∧
      ((x+1)*(y+1)).factorization p%2=1 := by
  have hdiv : 3∣x+i := by
    have hr : upperRad95 y ∣ y-x := by rw [hm]
    have h := (upperInclusion95 hxy).mpr hr
    have h0 := h 0 (by decide) 3 Nat.prime_three
    have h1 := h 1 (by decide) 3 Nat.prime_three
    have h2 := h 2 (by decide) 3 Nat.prime_three
    exact inertGap97 hxy hi Nat.prime_three (by decide) (by omega)
  have ho : ¬2∣part95 (x+i) (y+i) 1 := by
    intro hd
    have hcop : (part95 (x+i) (y+i) 1).Coprime (part95 (y+i) (x+i) 1) := by
      unfold part95
      rw [pow_one,pow_one,Nat.gcd_comm (y+i)]
      exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (by omega))
    exact Nat.prime_two.ne_one (Nat.eq_one_of_dvd_coprimes hcop hd he)
  have hd := residue (by omega) (by omega) hi (by decide)
  have hn := residue (by omega : 0<y+i) (by omega : 0<x+i)
    (w:=2) (by unfold represents96 at hi ⊢; rw [mul_comm (y+i)]; exact hi) (by decide)
  have hu := residue (by omega) (by omega) hj (by decide)
  simp only [ho,and_false,if_false] at hd
  simp only [he,and_self,if_true] at hn
  simp only [show (1:ℕ)≠2 by decide,false_and,if_false] at hu
  have ht : 3∣part95 (y+i) (x+i) 1 ∨ 3∣part95 (x+i) (y+i) 1 := by
    rcases lt_or_gt_of_ne hc with h|h
    · left; apply Nat.dvd_of_factorization_pos; rw [val (by omega) (by omega)]; omega
    right; apply Nat.dvd_of_factorization_pos; rw [val (by omega) (by omega)]; omega
  have hx2 : 2∣x := by
    have hh := he.trans (show part95 (y+i) (x+i) 1 ∣ y+i from Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
    have hr := upperRadMod96 (hx.trans hxy)
    omega
  have hl := localEq hx hxy hm hx2 hij
  have hmod : (x+1)*(x+j) ≡ 2 [MOD 3] := by
    unfold Nat.ModEq
    rw [Nat.mul_mod]
    rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [show (x+1)%3=1 by omega,show (x+2)%3=2 by omega]
    rw [show (x+1)%3=2 by omega,show (x+0)%3=1 by omega]
  have H := tab (v:=part95 (x+1) (y+1) 1) hu hn hd ht (by rw [hl]; exact hmod.add_left _)
  exact ⟨H,descent (by omega) (by omega) H⟩

/-- If the endpoint divisible by 3 is the upper multiple of four and
its exponent at 3 changes, the center has simultaneous odd changes
in opposite directions at two distinct odd primes. -/
theorem thirdBoth97 {x y i : ℕ} (hx : 0<x) (hxy : x<y)
    (hm : y-x=upperRad95 y)
    (hs : ∀ i : ℕ, i≤2 → ∀ p : ℕ, p.Prime → (p∣x+i ↔ p∣y+i))
    (h0 : ¬oddChange97 x y 0) (h2 : ¬oddChange97 x y 2)
    (hi : i≤2) (h3 : 3∣x+i) (h4 : 4∣y+i)
    (hc : (x+i).factorization 3 ≠ (y+i).factorization 3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p%8=7 ∧ q%3=2 ∧
      (q%8=1 ∨ q%8=7) ∧ (x+1).factorization p=1 ∧ (y+1).factorization q=1 ∧
      2≤(y+1).factorization p ∧ (y+1).factorization p%2=0 ∧
      2≤(x+1).factorization q ∧ (x+1).factorization q%2=0 := by
  obtain ⟨p,hp,h7,hp1,hp2,hp0⟩ := firstRise97 hx hxy hm hs h0 h2
  obtain ⟨k,j,hk,hj,hkj,hk1,hj1,hk2,hj2,hg,_,_⟩ :=
    concentration97 hx hxy (m:=1) (by simpa using hm) hs (k:=1) (by decide)
      (fun u hu hu' => by rcases (show u=0 ∨ u=2 by omega) with rfl|rfl; exact h0; exact h2)
  have he := hg.1
  have hki : k=i := by omega
  subst k
  have hij : (i=0 ∧ j=2) ∨ (i=2 ∧ j=0) := by omega
  have hr := upperRadMod96 (hx.trans hxy)
  have hn : 2∣part95 (y+i) (x+i) 1 := by
    have hu := Nat.dvd_gcd (show 2∣y+i by omega) (show 2∣x+i by omega)
    have hv : ¬4∣Nat.gcd (y+i) (x+i) := by
      intro h
      have := h.trans (Nat.gcd_dvd_right _ _)
      omega
    have eq : part95 (y+i) (x+i) 1 * Nat.gcd (y+i) (x+i) = y+i := by
      unfold part95
      rw [pow_one]
      exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hz : part95 (y+i) (x+i) 1 * Nat.gcd (y+i) (x+i) %4=0 := by rw [eq]; omega
    rw [Nat.mul_mod,show Nat.gcd (y+i) (x+i)%4=2 by omega] at hz
    omega
  obtain ⟨_,q,hq,hq3,hlt,hodd⟩ := thirdDrop97 hx hxy hm hij hk2 hj2 hn hc
  have hd : q∣x+1 := Nat.dvd_of_factorization_pos (by omega)
  have hb := (hs 1 (by decide) q hq).mp hd
  have hq1 : (y+1).factorization q=1 := by
    have hl := (hq.pow_dvd_iff_le_factorization (show y+1≠0 by omega)).mp
      (show q^1∣y+1 by rwa [pow_one])
    by_contra ht
    have hu := (hq.pow_dvd_iff_le_factorization (show x+1≠0 by omega)).mpr
      (show 2≤(x+1).factorization q by omega)
    have hw := (hq.pow_dvd_iff_le_factorization (show y+1≠0 by omega)).mpr
      (show 2≤(y+1).factorization q by omega)
    have hd' := Nat.dvd_sub hw hu
    rw [show y+1-(x+1)=y-x by omega,hm] at hd'
    have hh := (hq.pow_dvd_iff_le_factorization (show upperRad95 y≠0 by omega)).mp hd'
    have hqv := upperVal96 (hx.trans hxy) hq
      (show q∣block95 y from dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _)
    omega
  have hq8 : q%8=1 ∨ q%8=7 := by
    by_contra h
    have he2 : q≠2 := by intro e; subst q; omega
    have hqodd := hq.eq_two_or_odd
    have hb' : q%8=3 ∨ q%8=5 := by omega
    have hg' : q∣y-x := by rw [show y-x=y+1-(x+1) by omega]; exact Nat.dvd_sub hb hd
    have hu := hg.2 q hq hb' hg'
    apply hq.not_dvd_one
    rcases hij with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact (Nat.dvd_add_right hu).mp hd
    exact (Nat.dvd_add_right hd).mp hu
  rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply] at hodd
  exact ⟨p,q,hp,hq,by intro e; subst p; omega,h7,hq3,hq8,hp1,hq1,hp2,hp0,by omega,by omega⟩

end Stage97
