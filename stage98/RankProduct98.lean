import GapHalf98

/-! Multiplicative independence of five or six entries of a match. -/
namespace Stage98
set_option maxHeartbeats 1500000

private theorem indep {u v : ℕ} (hu : 1<u) (hv : 1<v)
    (hi : ∀ r s : ℕ, 0<r → 0<s → u^r ≠ v^s)
    {a b c d : ℕ} (h : u^a*v^b=u^c*v^d) : a=c ∧ b=d := by
  have aux {a b c d : ℕ} (he : u^a*v^b=u^c*v^d) (ha : a<c) : False := by
    have hb : d<b := by
      by_contra! hle
      exact (Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_right hu ha)
        (Nat.pow_le_pow_right (by omega : 0<v) hle) (by positivity)).ne he
    apply hi (c-a) (b-d) (by omega) (by omega)
    apply Nat.mul_left_cancel (show 0<u^a*v^d by positivity)
    calc
      _ = u^c*v^d := by rw [mul_right_comm,←pow_add,Nat.add_sub_of_le ha.le]
      _ = u^a*v^b := he.symm
      _ = _ := by rw [mul_assoc,←pow_add,Nat.add_sub_of_le hb.le]
  have ha : a=c := le_antisymm (not_lt.mp (aux h.symm)) (not_lt.mp (aux h))
  subst c
  exact ⟨rfl,(Nat.pow_right_inj hv).mp (Nat.mul_left_cancel (by positivity) h)⟩

private theorem pairIndep {x y i : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hi : i≤2)
    {a b c d : ℕ} (h : (x+i)^a*(y+i)^b=(x+i)^c*(y+i)^d) :
    a=c ∧ b=d := by
  obtain ⟨p,_,hp,_,_,hd,_⟩ := twoPrimes98 hx hxy hs hi
  have hu := hp.one_lt.trans_le (Nat.le_of_dvd (by omega : 0<x+i) hd)
  exact indep hu (by omega) (fun _ _ => rankTwo98 hx hxy hs hi) h

private theorem separate {A B C D : ℕ} (hc : 0<C) (h1 : A.Coprime D)
    (h2 : C.Coprime B) (h : A*B=C*D) : A=C ∧ B=D := by
  have e : A=C := Nat.dvd_antisymm
    (h1.dvd_of_dvd_mul_right (by rw [←h]; exact dvd_mul_right _ _))
    (h2.dvd_of_dvd_mul_right (by rw [h]; exact dvd_mul_right _ _))
  subst A
  exact ⟨rfl,Nat.mul_left_cancel hc h⟩

private theorem liftCoprime {u v A : ℕ} (h : ∀ p : ℕ, p.Prime → p∣u ∨ p∣v → ¬p∣A)
    (a b : ℕ) : (u^a*v^b).Coprime A := by
  apply Nat.coprime_of_dvd
  intro p hp hd
  exact h p hp ((hp.dvd_mul.mp hd).imp hp.dvd_of_dvd_pow hp.dvd_of_dvd_pow)

private theorem extractCenter {x y a b c d : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    {A B : ℕ}
    (hA : ∀ p : ℕ, p.Prime → p∣A → p∣x ∨ p∣x+2)
    (hB : ∀ p : ℕ, p.Prime → p∣B → p∣x ∨ p∣x+2)
    (h : (x+1)^a*(y+1)^b*A=(x+1)^c*(y+1)^d*B) :
    a=c ∧ b=d ∧ A=B := by
  have aux {z : ℕ} (hz : ∀ p : ℕ, p.Prime → p∣z → p∣x ∨ p∣x+2)
      (p : ℕ) (hp : p.Prime) (hd : p∣x+1 ∨ p∣y+1) : ¬p∣z := by
    intro ht
    have hu := hd.elim id ((hs 1 (by decide) p hp).mpr)
    apply hp.not_dvd_one
    rcases hz p hp ht with h'|h'
    · exact (Nat.dvd_add_right h').mp hu
    exact (Nat.dvd_add_right hu).mp h'
  obtain ⟨hh,he⟩ := separate (by positivity) (liftCoprime (aux hB) _ _)
      (liftCoprime (aux hA) _ _) h
  obtain ⟨rfl,rfl⟩ := pairIndep hx hxy hs (i:=1) (by decide) hh
  exact ⟨rfl,rfl,he⟩

private theorem ends {x y a b c d : ℕ}
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (p : ℕ) (hp : p.Prime) (hd : p∣x^a*y^b*((x+2)^c*(y+2)^d)) :
    p∣x ∨ p∣x+2 := by
  rcases hp.dvd_mul.mp hd with h|h
  · left
    exact (hp.dvd_mul.mp h).elim hp.dvd_of_dvd_pow
      (fun hh => (hs 0 (by decide) p hp).mpr (hp.dvd_of_dvd_pow hh))
  right
  exact (hp.dvd_mul.mp h).elim hp.dvd_of_dvd_pow
    (fun hh => (hs 2 (by decide) p hp).mpr (hp.dvd_of_dvd_pow hh))

private theorem separateEnds {x y i j a b c d a' b' c' d' : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hi : i=0 ∨ i=2)
    (hj : i+j=2) (he : (x+i)%2=1 ∨ (x+i)%4=2 ∧ (y+i)%4=2)
    (h : (x+i)^a*(y+i)^b*((x+j)^c*(y+j)^d) =
         (x+i)^a'*(y+i)^b'*((x+j)^c'*(y+j)^d')) :
    a=a' ∧ b=b' ∧ c=c' ∧ d=d' := by
  have data : ∃ w z e : ℕ, x+i=e*w ∧ y+i=e*z ∧ 0<e ∧ e≤2 ∧ ¬2∣w ∧
      (∀ a b c d : ℕ, w^a*z^b=w^c*z^d → a=c ∧ b=d) := by
    rcases he with ho|⟨h1,h2⟩
    · exact ⟨x+i,y+i,1,by simp,by simp,by decide,by decide,by omega,
        fun _ _ _ _ => pairIndep hx hxy hs (by omega)⟩
    obtain ⟨p,q,hp,_,_,hp2,_,hd,_⟩ := twoOdd98 hx hxy hs hi h1 h2
    have hu := hp.two_le
    have hle := Nat.le_of_dvd (by omega : 0<x+i) hd
    exact ⟨(x+i)/2,(y+i)/2,2,by omega,by omega,by decide,by decide,by omega,
      fun _ _ _ _ => indep (by omega) (by omega)
        (fun _ _ => rankHalf98 hx hxy hs hi (by omega))⟩
  obtain ⟨w,z,e,ex,ey,ep,el,hw,hin⟩ := data
  have aux (r s u v p : ℕ) (hp : p.Prime) (hd : p∣w ∨ p∣z) :
      ¬p∣e^r*e^s*((x+j)^u*(y+j)^v) := by
    have pp := hp.two_le
    have hg : p∣x+i := by
      rcases hd with hd|hd
      · rw [ex]; exact dvd_mul_of_dvd_right hd _
      exact (hs i (by omega) p hp).mpr (by rw [ey]; exact dvd_mul_of_dvd_right hd _)
    have h2 : p≠2 := by
      rintro rfl
      rcases he with ho|ho
      · omega
      rcases hd with hd|hd
      · exact hw hd
      rcases (show e=1 ∨ e=2 by omega) with h1|h1 <;> subst e <;> omega
    intro ht
    rcases hp.dvd_mul.mp ht with ht|ht
    · have he' : p∣e := (hp.dvd_mul.mp ht).elim hp.dvd_of_dvd_pow hp.dvd_of_dvd_pow
      have := Nat.le_of_dvd ep he'
      omega
    have hu : p∣x+j := (hp.dvd_mul.mp ht).elim hp.dvd_of_dvd_pow
      (fun h => (hs j (by omega) p hp).mpr (hp.dvd_of_dvd_pow h))
    rcases hi with rfl|rfl
    · have := Nat.le_of_dvd (by omega : 0<x+j-(x+0)) (Nat.dvd_sub hu hg)
      omega
    have := Nat.le_of_dvd (by omega : 0<x+2-(x+j)) (Nat.dvd_sub hg hu)
    omega
  have hh : w^a*z^b*(e^a*e^b*((x+j)^c*(y+j)^d)) =
      w^a'*z^b'*(e^a'*e^b'*((x+j)^c'*(y+j)^d')) := by
    rw [ex,ey,mul_pow,mul_pow,mul_pow,mul_pow] at h
    convert h using 1 <;> ring
  have hw' : 0<w := Nat.pos_of_mul_pos_left (show 0<e*w by omega)
  have hz' : 0<z := Nat.pos_of_mul_pos_left (show 0<e*z by omega)
  obtain ⟨hp,_⟩ := separate (by positivity) (liftCoprime (aux _ _ _ _) _ _)
      (liftCoprime (aux _ _ _ _) _ _) hh
  obtain ⟨rfl,rfl⟩ := hin _ _ _ _ hp
  have hy := hx.trans hxy
  exact ⟨rfl,rfl,pairIndep hx hxy hs (by omega) (Nat.mul_left_cancel (by positivity) h)⟩

/-- The order of the exponents is x, y, x+1, y+1, x+2, y+2. -/
def sixProduct98 (x y a b c d e f : ℕ) :=
  x^a * y^b * (x+1)^c * (y+1)^d * (x+2)^e * (y+2)^f

private theorem center {x y a b c d e f a' b' c' d' e' f' : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (h : sixProduct98 x y a b c d e f=sixProduct98 x y a' b' c' d' e' f') :
    c=c' ∧ d=d' ∧ x^a*y^b*((x+2)^e*(y+2)^f)=x^a'*y^b'*((x+2)^e'*(y+2)^f') := by
  apply extractCenter hx hxy hs (ends hs) (ends hs)
  unfold sixProduct98 at h
  convert h using 1 <;> ring

/-- All six entries are multiplicatively independent for odd starts or
when the starts agree modulo four. -/
theorem rankSix98 {x y a b c d e f a' b' c' d' e' f' : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (ho : x%2=1 ∨ x%4=y%4)
    (h : sixProduct98 x y a b c d e f=sixProduct98 x y a' b' c' d' e' f') :
    a=a' ∧ b=b' ∧ c=c' ∧ d=d' ∧ e=e' ∧ f=f' := by
  obtain ⟨rfl,rfl,he⟩ := center hx hxy hs h
  by_cases hx4 : x%4=0
  · rw [mul_comm,mul_comm (x^a'*y^b')] at he
    obtain ⟨h1,h2,h3,h4⟩ := separateEnds (i:=2) (j:=0) hx hxy hs
      (by decide) (by decide) (by omega) he
    exact ⟨h3,h4,rfl,rfl,h1,h2⟩
  obtain ⟨h1,h2,h3,h4⟩ := separateEnds (i:=0) (j:=2) hx hxy hs
    (by decide) (by decide) (by omega) he
  exact ⟨h1,h2,rfl,rfl,h3,h4⟩

private theorem balance {x y i j a b e f a' b' e' f' : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hi : i=0 ∨ i=2) (hj : i+j=2)
    (he : (x+i)^a*(y+i)^b*((x+j)^e*(y+j)^f) =
          (x+i)^a'*(y+i)^b'*((x+j)^e'*(y+j)^f')) :
    (a=a' ∧ b=b') ∨ (a<a' ∧ b'<b) ∨ (a'<a ∧ b<b') := by
  obtain ⟨p,q,hp,hq,hne,hp',hq'⟩ := twoPrimes98 hx hxy hs (by omega : i≤2)
  obtain ⟨r,hr,hr2,hd⟩ : ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r∣x+i := by
    by_cases h : p=2
    · exact ⟨q,hq,by omega,hq'⟩
    exact ⟨p,hp,h,hp'⟩
  have hn : ¬r∣x+j := by
    intro ht
    have := hr.two_le
    rcases hi with rfl|rfl
    · have := Nat.le_of_dvd (by omega : 0<x+j-(x+0)) (Nat.dvd_sub ht hd)
      omega
    have := Nat.le_of_dvd (by omega : 0<x+2-(x+j)) (Nat.dvd_sub hd ht)
    omega
  have hm : ¬r∣y+j := fun ht => hn ((hs j (by omega) r hr).mpr ht)
  have hy := hx.trans hxy
  have hv (u v w z : ℕ) :
      ((x+i)^u*(y+i)^v*((x+j)^w*(y+j)^z)).factorization r =
      u*(x+i).factorization r+v*(y+i).factorization r := by
    rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd hn,Nat.factorization_eq_zero_of_not_dvd hm,
      mul_zero,add_zero]
  have h := congrArg (fun z : ℕ => z.factorization r) he
  dsimp only at h
  rw [hv,hv] at h
  have hu := hr.factorization_pos_of_dvd (by omega : x+i≠0) hd
  have hw := hr.factorization_pos_of_dvd (by omega : y+i≠0) ((hs i (by omega) r hr).mp hd)
  rcases lt_trichotomy a a' with ha|ha|ha
  · have := Nat.mul_lt_mul_of_pos_right ha hu
    exact Or.inr (Or.inl ⟨ha,lt_of_not_ge (fun hb => by
      have := Nat.mul_le_mul_right ((y+i).factorization r) hb; omega)⟩)
  · subst a'
    exact Or.inl ⟨rfl,Nat.mul_right_cancel hw (Nat.add_left_cancel h)⟩
  have := Nat.mul_lt_mul_of_pos_right ha hu
  exact Or.inr (Or.inr ⟨ha,lt_of_not_ge (fun hb => by
    have := Nat.mul_le_mul_right ((y+i).factorization r) hb; omega)⟩)

/-- Unconditionally, any nontrivial equality changes both endpoint pairs
and the two exponents in each such pair move in opposite directions. -/
theorem rankAlternative98 {x y a b c d e f a' b' c' d' e' f' : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (h : sixProduct98 x y a b c d e f=sixProduct98 x y a' b' c' d' e' f') :
    c=c' ∧ d=d' ∧ ((a=a' ∧ b=b' ∧ e=e' ∧ f=f') ∨
      (((a<a' ∧ b'<b) ∨ (a'<a ∧ b<b')) ∧ ((e<e' ∧ f'<f) ∨ (e'<e ∧ f<f')))) := by
  obtain ⟨rfl,rfl,he⟩ := center hx hxy hs h
  refine ⟨rfl,rfl,?_⟩
  have hy := hx.trans hxy
  rcases balance (i:=0) (j:=2) hx hxy hs (by decide) (by decide) he with ⟨rfl,rfl⟩|hl
  · exact Or.inl ⟨rfl,rfl,pairIndep (i:=2) hx hxy hs (by decide)
      (Nat.mul_left_cancel (by positivity) he)⟩
  rw [mul_comm,mul_comm (x^a'*y^b')] at he
  rcases balance (i:=2) (j:=0) hx hxy hs (by decide) (by decide) he with ⟨rfl,rfl⟩|hr
  · obtain ⟨rfl,rfl⟩ := pairIndep (i:=0) hx hxy hs (by decide)
      (Nat.mul_left_cancel (by positivity) he)
    exact Or.inl ⟨rfl,rfl,rfl,rfl⟩
  exact Or.inr ⟨hl,hr⟩

/-- Deleting any one of the four endpoint entries leaves five
multiplicatively independent entries, without a congruence assumption. -/
theorem rankFive98 {x y a b c d e f a' b' c' d' e' f' : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i))
    (h : sixProduct98 x y a b c d e f=sixProduct98 x y a' b' c' d' e' f')
    (ho : a=a' ∨ b=b' ∨ e=e' ∨ f=f') :
    a=a' ∧ b=b' ∧ c=c' ∧ d=d' ∧ e=e' ∧ f=f' := by
  have := rankAlternative98 hx hxy hs h
  omega

end Stage98
