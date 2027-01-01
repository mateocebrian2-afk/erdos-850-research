import Main102

/-! A single multiplicative parameter modulo a divisor common to the gap
and the two outer positions. Both orientations of the primitive row work. -/
namespace Stage102
open Stage98 Stage99
set_option maxHeartbeats 1300000

private theorem bezout102 {a b : ℕ} (ha : 0<a) (hb : 0<b) (hc : Nat.Coprime a b) :
    ∃ u v : ℕ, a*u=b*v+1 := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.totient_pos.mpr hb).ne'
  have h := Nat.ModEq.pow_totient hc
  rw [hi,pow_succ'] at h
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' (Nat.mul_pos ha (Nat.pow_pos ha))).mp h.symm
  exact ⟨a^i,v,by have := Nat.mul_pos ha (Nat.pow_pos (n:=i) ha); omega⟩

private theorem orient102 {a b c d : ℕ} (ha : 0<a) (hb : 0<b) (hc : Nat.Coprime a b) :
    ∃ u v : ℕ, a*u=b*v+1 ∧ (Odd (u*c+v*d) ∨ (Even c ∧ Even d)) := by
  obtain ⟨u,v,hu⟩ := bezout102 ha hb hc
  by_cases hh : Odd (u*c+v*d) ∨ (Even c ∧ Even d)
  · exact ⟨u,v,hu,hh⟩
  refine ⟨u+b,v+a,by rw [mul_add,mul_add,hu,mul_comm b a]; omega,Or.inl ?_⟩
  rw [Nat.odd_iff]
  rw [Nat.odd_iff,Nat.even_iff,Nat.even_iff] at hh
  have hm := congrArg (·%2) hu
  dsimp only at hm
  rw [Nat.add_mod,Nat.mul_mod a,Nat.mul_mod b] at hm
  have he : (u*c+v*d)%2=0 := by omega
  rw [Nat.add_mod,Nat.mul_mod,Nat.mul_mod v] at he
  rw [Nat.add_mod,Nat.mul_mod,Nat.mul_mod (v+a),Nat.add_mod u,Nat.add_mod v]
  have tab : ∀ a b c d u v : Fin 2, (a.val*u.val)%2=((b.val*v.val)%2+1%2)%2 →
      ((u.val*c.val)%2+(v.val*d.val)%2)%2=0 → ¬(c.val=0 ∧ d.val=0) →
      ((((u.val+b.val)%2)*c.val)%2+(((v.val+a.val)%2)*d.val)%2)%2=1 := by decide
  exact tab ⟨a%2,by omega⟩ ⟨b%2,by omega⟩ ⟨c%2,by omega⟩ ⟨d%2,by omega⟩
    ⟨u%2,by omega⟩ ⟨v%2,by omega⟩ hm he (fun h => hh (Or.inr h))

private theorem cancel102 {G T M i j : ℕ} (hc : M.Coprime G) (ht : T^2 ≡ 1 [MOD M])
    (he : G^i ≡ G^j*T [MOD M]) : G^diffFlip99 i j ≡ T [MOD M] := by
  have aux {a b : ℕ} (hab : b≤a) (h : G^a ≡ G^b*T [MOD M]) : G^(a-b) ≡ T [MOD M] := by
    apply Nat.ModEq.cancel_left_of_coprime (hc.pow_right b).gcd_eq_one
    rwa [←pow_add,Nat.add_sub_of_le hab]
  unfold diffFlip99
  rcases le_total j i with hj|hi
  · rw [Nat.sub_eq_zero_of_le hj,add_zero]
    exact aux hj he
  rw [Nat.sub_eq_zero_of_le hi,zero_add]
  apply aux hi
  have h := he.mul_right T
  rw [mul_assoc,←pow_two] at h
  exact ((h.trans (ht.mul_left _)).trans (by rw [mul_one])).symm

/-- The same generator works on both sides. A square on the other row
changes the value of the determinant power from 1 to the common center. -/
theorem generator102 {P Q X Y M a b c d : ℕ} (ha : 0<a) (hb : 0<b)
    (hc : Nat.Coprime a b) (hx : X=P^a*Q^b) (hy : Y=P^c*Q^d)
    (hm : X ≡ Y [MOD M]) (hs : X^2 ≡ 1 [MOD M]) :
    ∃ u v G : ℕ, a*u=b*v+1 ∧ G=P^v*Q^u ∧ P*G^b=X^u ∧ G^a=X^v*Q ∧
      M.Coprime G ∧ G^diffFlip99 (a*d) (b*c) ≡
        (if Even c ∧ Even d then X else 1) [MOD M] := by
  obtain ⟨u,v,hu,ho⟩ := orient102 (c:=c) (d:=d) ha hb hc
  let G := P^v*Q^u
  have hP : P*G^b=X^u := by
    unfold G
    rw [hx,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,hu,
      mul_comm v b,mul_comm u b,pow_succ',mul_assoc]
  have hQ : G^a=X^v*Q := by
    unfold G
    rw [hx,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,
      mul_comm u a,hu,mul_comm v a,pow_succ,mul_assoc]
  have hcx : M.Coprime (X^2) := Nat.coprime_iff_gcd_eq_one.mpr
    (by rw [Nat.gcd_comm,hs.gcd_eq,Nat.gcd_one_left])
  have hcx' := hcx.of_dvd_right (dvd_pow_self X (by decide : 2≠0))
  rw [hx,Nat.coprime_mul_iff_right] at hcx'
  have hg : M.Coprime G := Nat.coprime_mul_iff_right.mpr
    ⟨(hcx'.1.of_dvd_right (dvd_pow_self P ha.ne')).pow_right v,
      (hcx'.2.of_dvd_right (dvd_pow_self Q hb.ne')).pow_right u⟩
  refine ⟨u,v,G,hu,rfl,hP,hQ,hg,?_⟩
  have hh : G^(a*d)*X^(u*c)=G^(b*c)*X^(v*d)*Y := by
    rw [pow_mul,pow_mul,hQ,←hP,hy,mul_pow,mul_pow,←pow_mul,←pow_mul]
    simp only [mul_assoc,mul_comm,mul_left_comm]
  have h2 (t : ℕ) : X^t*X^t ≡ 1 [MOD M] := by
    rw [←pow_two,←pow_mul,mul_comm t,pow_mul]
    simpa only [one_pow] using hs.pow t
  have he : G^(a*d) ≡ G^(b*c)*X^(u*c+v*d+1) [MOD M] := by
    calc
      _ ≡ G^(a*d)*(X^(u*c)*X^(u*c)) [MOD M] := by
        simpa only [mul_one] using (h2 (u*c)).symm.mul_left (G^(a*d))
      _ = G^(b*c)*X^(v*d)*Y*X^(u*c) := by rw [←mul_assoc,hh]
      _ ≡ G^(b*c)*X^(v*d)*X*X^(u*c) [MOD M] := (hm.symm.mul_left _).mul_right _
      _ = _ := by rw [pow_succ,pow_add]; ac_rfl
  have ht := cancel102 hg (by rw [pow_two]; exact h2 _) he
  split
  next hh =>
    obtain ⟨t,ht'⟩ := (hh.1.mul_left u).add (hh.2.mul_left v)
    rw [ht',pow_succ,pow_add] at ht
    exact ht.trans (by simpa only [one_mul] using (h2 t).mul_right X)
  next hh =>
    obtain ⟨t,ht'⟩ := ho.resolve_right hh
    rw [show u*c+v*d+1=(t+1)+(t+1) by omega,pow_add] at ht
    exact ht.trans (h2 (t+1))


private theorem orderSign102 {G D X p : ℕ} (hp : p.Prime) (hp2 : p≠2) (hd : D≠0)
    (hc : p.Coprime G) (hg : G^D ≡ X [MOD p]) (hh : X^2 ≡ 1 [MOD p]) (hr : p∣X+1) :
    2^(D.factorization 2+1) ∣ p-1 := by
  obtain ⟨k,m,hm,hk⟩ := Nat.exists_eq_two_pow_mul_odd (show p-1≠0 by have := hp.one_lt; omega)
  have ht : D.factorization 2 < k := by
    by_contra! h
    obtain ⟨t,he⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization hd).mpr h
    have hu := Nat.ModEq.pow_totient hc.symm
    rw [Nat.totient_prime hp] at hu
    have ha := (hg.pow m).symm
    rw [←pow_mul,show D*m=(p-1)*t by rw [he,hk]; ac_rfl,pow_mul] at ha
    have hb := ha.trans (hu.pow t)
    rw [one_pow] at hb
    obtain ⟨i,hi⟩ := hm
    rw [hi,pow_succ,pow_mul] at hb
    have h1 := (hh.pow i).mul_right X
    rw [one_pow,one_mul] at h1
    have h2 : p∣2 := ((h1.symm.trans hb).add_right 1).dvd_iff (dvd_refl p) |>.mp hr
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  rw [hk]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ ht) _

/-- At every odd prime of the right endpoint, a square in the second row
forces the 2-part of the determinant to be strictly smaller than that of p-1. -/
theorem squareOrder102 {P Q X Y a b c d p : ℕ} (ha : 0<a) (hb : 0<b)
    (hc : Nat.Coprime a b) (hx : X=P^a*Q^b) (hy : Y=P^c*Q^d)
    (he : Even c) (hf : Even d) (hne : a*d≠b*c)
    (hp : p.Prime) (hp2 : p≠2) (hr : p∣X+1) (hs : p∣Y+1) :
    2^((diffFlip99 (a*d) (b*c)).factorization 2+1) ∣ p-1 := by
  have hm : X ≡ Y [MOD p] :=
    Nat.ModEq.add_right_cancel' 1 (hr.modEq_zero_nat.trans hs.modEq_zero_nat.symm)
  have ht : X^2 ≡ 1 [MOD p] := by
    have hh := hr.modEq_zero_nat.mul_right X
    rw [zero_mul,add_mul,one_mul] at hh
    have hl := hr.modEq_zero_nat
    rw [add_comm X 1] at hl
    rw [pow_two]
    exact Nat.ModEq.add_right_cancel' X (hh.trans hl.symm)
  obtain ⟨u,v,G,_,_,_,_,hg,hd⟩ := generator102 ha hb hc hx hy hm ht
  rw [if_pos ⟨he,hf⟩] at hd
  exact orderSign102 hp hp2 (by unfold diffFlip99; omega) hg hd ht hr


theorem matchSquareOrder102 {x y P Q a b c d : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (h6 : (x*(x+1)*(x+2)).primeFactors.card≤6)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (he : x+1=P^a*Q^b) (hf : y+1=P^c*Q^d)
    (ec : Even c) (ed : Even d) :
    ∀ p : ℕ, p.Prime → p≠2 → p∣x+2 →
      2^((diffFlip99 (a*d) (b*c)).factorization 2+1) ∣ p-1 := by
  have hn : ¬Nat.Coprime c d := by
    intro ht
    have hh := Nat.dvd_gcd (even_iff_two_dvd.mp ec) (even_iff_two_dvd.mp ed)
    rw [ht.gcd_eq_one] at hh
    omega
  have hab := (coprimeRow102 hx hxy hs h6 ha hc he hf).resolve_right hn
  have hne : a*d≠b*c := by
    intro h
    apply rankTwo98 hx hxy hs (by decide : 1≤2) hc ha
    rw [he,hf,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,←h,mul_comm d a,mul_comm c a]
  intro p hp hp2 hd
  exact squareOrder102 ha hb hab he hf ec ed hne hp hp2 hd ((hs 2 (by decide) p hp).mp hd)

end Stage102
