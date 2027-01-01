import Pell96

/-! Prime support of the real coordinate in a positive Pell orbit. -/
namespace Stage96
set_option maxHeartbeats 1500000

private def reflection96 (f : ℕ → ℕ) : Prop :=
  ∀ i j : ℕ, f (i+2*j) + f i = 2*f j*f (i+j)

private theorem linearTerms {f : ℕ → ℕ} (h0 : f 0 = 1) (h : reflection96 f)
    (t s : ℕ) :
    ∃ a b : ℤ, (f (t*(2*s)) : ℤ) = (-1)^s + a*(f t:ℤ)^2 ∧
      (f (t*(2*s+1)):ℤ) = (-1)^s*(2*(s:ℤ)+1)*f t + b*(f t:ℤ)^3 := by
  induction s with
  | zero => exact ⟨0,0,by simp [h0],by simp⟩
  | succ s ih =>
    obtain ⟨a,b,he,ho⟩ := ih
    let a' : ℤ := 2*(-1)^s*(2*(s:ℤ)+1) + 2*b*(f t:ℤ)^2-a
    have H (k : ℕ) :
        (f (t*(k+2)):ℤ) + f (t*k) = 2*(f t:ℤ)*f (t*(k+1)) := by
      have hh := h (t*k) t
      rw [show t*k+2*t=t*(k+2) by ring,show t*k+t=t*(k+1) by ring] at hh
      exact_mod_cast hh
    have h1 := H (2*s)
    rw [he,ho] at h1
    have ha : (f (t*(2*(s+1))):ℤ) = (-1)^(s+1) + a'*(f t:ℤ)^2 := by
      rw [show 2*(s+1)=2*s+2 by ring,pow_succ]
      unfold a'
      linarith only [h1]
    refine ⟨a',2*a'-b,ha,?_⟩
    have h2 := H (2*s+1)
    rw [show 2*s+1+1=2*(s+1) by ring,ho,ha] at h2
    rw [show 2*(s+1)+1=2*s+1+2 by ring]
    push_cast
    rw [pow_succ (-1 : ℤ) s] at h2 ⊢
    linarith only [h2]

private theorem oddTerm {f : ℕ → ℕ} (h0 : f 0 = 1) (h : reflection96 f)
    {t n : ℕ} (ht : 0 < f t) (hn : Odd n) :
    ∃ V : ℕ, f (t*n) = f t*V ∧ ∀ d : ℕ, d ∣ V → d ∣ f t ^ 2 → d ∣ n := by
  obtain ⟨s,rfl⟩ := hn
  obtain ⟨_,b,_,hb⟩ := linearTerms h0 h t s
  have he : (f (t*(2*s+1)):ℤ) = (f t:ℤ) *
      ((-1)^s*(2*(s:ℤ)+1) + b*(f t:ℤ)^2) := by rw [hb]; ring
  have hd : f t ∣ f (t*(2*s+1)) := Int.natCast_dvd_natCast.mp ⟨_,he⟩
  obtain ⟨V,hV⟩ := hd
  refine ⟨V,hV,?_⟩
  intro d hdv hdt
  rw [hV,Nat.cast_mul] at he
  have e := mul_left_cancel₀ (by positivity : (f t:ℤ) ≠ 0) he
  apply Int.natCast_dvd_natCast.mp
  push_cast
  apply (IsUnit.pow s isUnit_neg_one).dvd_mul_left.mp
  rw [←sub_eq_iff_eq_add.mpr e]
  apply dvd_sub (Int.natCast_dvd_natCast.mpr hdv)
  exact dvd_mul_of_dvd_right (by exact_mod_cast hdt) _

private theorem factorStep {p q V Z : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hz : q ∣ Z) (hv : 0 < V) (hs : ∀ d : ℕ, d ∣ V → d ∣ Z^2 → d ∣ p) :
    V.factorization q ≤ p.factorization q := by
  by_cases hd : q ∣ V
  · have e := (Nat.prime_dvd_prime_iff_eq hq hp).mp
      (hs q hd (hz.trans (dvd_pow_self _ (by decide : 2 ≠ 0))))
    subst q
    rw [hp.factorization_self]
    by_contra! h
    have bad : p^2 ∣ p := hs _ ((hp.pow_dvd_iff_le_factorization hv.ne').mpr h)
      (pow_dvd_pow_of_dvd hz _)
    have h' := (hp.pow_dvd_iff_le_factorization hp.ne_zero).mp bad
    rw [hp.factorization_self] at h'
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd hd]
  exact Nat.zero_le _

private theorem liftOdd {f : ℕ → ℕ} (h0 : f 0 = 1) (h : reflection96 f)
    (hf : ∀ i, 0 < f i) {t n q : ℕ} (hn : Odd n) (hq : q.Prime) (hd : q ∣ f t) :
    (f (t*n)).factorization q ≤ (f t).factorization q + n.factorization q := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n=1
    · simp [he]
    obtain ⟨p,hp,m,hm⟩ := Nat.exists_prime_and_dvd he
    have hpm := Nat.odd_mul.mp (hm ▸ hn : Odd (p*m))
    have hmpos : 0<m := by obtain ⟨s,hs⟩ := hpm.2; omega
    have hmn : m<n := by rw [hm]; nlinarith [hp.one_lt]
    have hq' := ih _ hmn hpm.2
    obtain ⟨u,hu,_⟩ := oddTerm h0 h (hf t) hpm.2
    have hd' : q ∣ f (t*m) := hd.trans ⟨u,hu⟩
    obtain ⟨V,hV,hs⟩ := oddTerm h0 h (hf (t*m)) hpm.1
    have hv : 0<V := Nat.pos_of_mul_pos_left (hV ▸ hf (t*m*p))
    have hs' := factorStep hp hq hd' hv hs
    rw [hm, mul_comm p m,←mul_assoc,hV,Nat.factorization_mul (hf _).ne' hv.ne',
        Nat.factorization_mul hmpos.ne' hp.ne_zero]
    simp only [Finsupp.add_apply]
    omega

private theorem firstIndex {f : ℕ → ℕ} (h : reflection96 f)
    {G t : ℕ} (ht : 0 < t) (hd : G ∣ f t)
    (hmin : ∀ i, G ∣ f i → t ≤ i) (k : ℕ) (hk : G ∣ f k) :
    ∃ r : ℕ, Odd r ∧ k = t*r := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have htk := hmin k hk
    by_cases he : k=t
    · exact ⟨1,by decide,by omega⟩
    by_cases hlt : k < 2*t
    · have h' := h (2*t-k) (k-t)
      rw [show 2*t-k+2*(k-t) = k by omega,show 2*t-k+(k-t)=t by omega] at h'
      have hbad : G ∣ f (2*t-k) := by
        apply (Nat.dvd_add_right hk).mp
        rw [h']
        exact dvd_mul_of_dvd_right hd _
      have := hmin _ hbad
      omega
    have h' := h (k-2*t) t
    rw [show k-2*t+2*t=k by omega] at h'
    have hnew : G ∣ f (k-2*t) := by
      apply (Nat.dvd_add_right hk).mp
      rw [h']
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
    obtain ⟨r,⟨a,ha⟩,hr⟩ := ih _ (by omega) hnew
    exact ⟨r+2,⟨a+1,by omega⟩,by rw [mul_add]; omega⟩

private theorem pellReflect {W g : ℕ} (hg : W^2=g+1) : reflection96 (cos96 W g) := by
  intro i j
  rw [show i+2*j=i+j+j by omega, (addition96 W g (i+j) j).1,
      (addition96 W g i j).1,(addition96 W g i j).2]
  nlinarith only [congrArg (cos96 W g i * ·) (norm96 hg j)]

private theorem growthOdd {f : ℕ → ℕ} (h0 : f 0 = 1) (h : reflection96 f)
    (ha : ∀ i j, f i*f j ≤ f (i+j)) {t n : ℕ} (ht : 1 < f t)
    (hn : Odd n) (hn' : 3 ≤ n) : (f t*n)^3 < 9*f (t*n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n=3
    · subst n
      have h2 := h 0 t
      have h3 := h t t
      rw [h0,zero_add,zero_add] at h2
      rw [show t+2*t=t*3 by omega,show t+t=2*t by omega] at h3
      have e : f (t*3)+3*f t = 4*f t^3 := by
        nlinarith only [h3,congrArg (f t*·) h2]
      have hsq : 3 < f t^2 := by nlinarith
      nlinarith only [e,Nat.mul_lt_mul_of_pos_left hsq (show 0<f t by omega)]
    obtain ⟨s,hs⟩ := hn
    obtain ⟨m,hm,rfl⟩ : ∃ m : ℕ, 3 ≤ m ∧ n=m+2 := ⟨n-2,by omega,by omega⟩
    have ih' := ih m (by omega) ⟨s-1,by omega⟩ hm
    have hinc : 7*f (t*m) ≤ f (t*(m+2)) := by
      have h' := h (t*m) t
      rw [show t*m+2*t=t*(m+2) by ring] at h'
      have hs' : 4 ≤ f t^2 := by nlinarith
      nlinarith only [h', Nat.mul_le_mul_right (f (t*m)) hs',
        Nat.mul_le_mul_left (f t) (ha (t*m) t)]
    have hc : (m+2)^3 ≤ 7*m^3 := by
      have hh := Nat.pow_le_pow_left (show 3*(m+2) ≤ 5*m by omega) 3
      rw [mul_pow,mul_pow] at hh
      omega
    rw [mul_pow] at ih' ⊢
    nlinarith only [ih',hinc,Nat.mul_le_mul_left (f t^3) hc]

private theorem supported {f : ℕ → ℕ} (h0 : f 0 = 1) (h : reflection96 f)
    (hf : ∀ i, 0 < f i) {t n X Y : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (he : Nat.gcd X Y = f t) (hn : Odd n) (ey : Y=f (t*n)) (k : ℕ) :
    Nat.gcd Y (X^k) ∣ f t*n := by
  have hn' : 0<n := by obtain ⟨s,hs⟩ := hn; omega
  have hd := Nat.gcd_pos_of_pos_left (X^k) hy
  apply (Nat.factorization_le_iff_dvd hd.ne' (Nat.mul_pos (hf t) hn').ne').mp
  intro p
  by_cases hp : p.Prime
  · by_cases d : p ∣ Nat.gcd Y (X^k)
    · have hft : p ∣ f t := by
        rw [←he]
        exact Nat.dvd_gcd (hp.dvd_of_dvd_pow (d.trans (Nat.gcd_dvd_right _ _)))
          (d.trans (Nat.gcd_dvd_left _ _))
      have hlim := liftOdd h0 h hf hn hp hft
      rw [Nat.factorization_gcd hy.ne' (by positivity),Nat.factorization_mul (hf _).ne' hn'.ne']
      simp only [Finsupp.inf_apply,Finsupp.add_apply]
      rw [ey]
      exact le_trans (min_le_left _ _) hlim
    rw [Nat.factorization_eq_zero_of_not_dvd d]
    exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Nat.zero_le _

/-- If the two outer products have the same square class, then even
the part of the larger center supported on the smaller one is small.
The parameter k can be taken arbitrarily large. -/
theorem centerCube96 {A B X Y : ℕ} (hA : X^2=A+1) (hB : Y^2=B+1)
    (hx : 1<X) (hxy : X<Y) (hs : IsSquare (A*B)) (k : ℕ) :
    Nat.gcd Y (X^k) ^ 3 < 9*Y := by
  have hx' : 0 < X := by omega
  have hy : 0 < Y := by omega
  by_cases he : Nat.gcd X Y = 1
  · have hc : X.Coprime Y := he
    rw [(hc.symm.pow_right k).gcd_eq_one,one_pow]
    omega
  have hg1 : 1 < Nat.gcd X Y := by
    have := Nat.gcd_pos_of_pos_left Y hx'
    omega
  obtain ⟨W,hw,_,hg⟩ := commonPell96 hA hB hx hxy hs
  obtain ⟨a,b,ea,eb,_⟩ := splitSquares96 (by nlinarith : 0<A) (by nlinarith : 0<B) hs
  rw [ea] at hA
  rw [eb] at hB
  obtain ⟨i,hi,_⟩ := pellPowers96 hw hg hA
  obtain ⟨j,hj,_⟩ := pellPowers96 hw hg hB
  let f := cos96 W (Nat.gcd A B)
  have h0 : f 0 = 1 := rfl
  have hr : reflection96 f := pellReflect hg
  have hadd (i j : ℕ) : f i*f j ≤ f (i+j) := by
    unfold f
    rw [(addition96 W (Nat.gcd A B) i j).1]
    omega
  have hf (i : ℕ) : 0 < f i := by
    induction i with
    | zero => rw [h0]; decide
    | succ i ih => exact lt_of_lt_of_le (Nat.mul_pos ih (show 0<f 1 by
        unfold f; rw [cosOne96]; omega)) (hadd i 1)
  have hex : ∃ t, Nat.gcd X Y ∣ f t :=
    ⟨i,by change Nat.gcd X Y ∣ cos96 W (Nat.gcd A B) i; rw [←hi]; exact Nat.gcd_dvd_left _ _⟩
  let t := Nat.find hex
  have hd : Nat.gcd X Y ∣ f t := Nat.find_spec hex
  have ht : 0 < t := by
    by_contra! h
    rw [show t=0 by omega,h0] at hd
    exact he (Nat.eq_one_of_dvd_one hd)
  have H := firstIndex hr ht hd (fun _ h => Nat.find_min' hex h)
  obtain ⟨u,hu,iu⟩ := H i (by rw [show f i = X from hi.symm]; exact Nat.gcd_dvd_left _ _)
  obtain ⟨v,hv,jv⟩ := H j (by rw [show f j = Y from hj.symm]; exact Nat.gcd_dvd_right _ _)
  have hxv : X = f (t*u) := by rw [←iu]; exact hi
  have hyv : Y = f (t*v) := by rw [←jv]; exact hj
  have hgt : Nat.gcd X Y = f t := by
    apply Nat.dvd_antisymm hd
    apply Nat.dvd_gcd
    · rw [hxv]
      obtain ⟨z,hz,_⟩ := oddTerm h0 hr (hf t) hu
      exact ⟨z,hz⟩
    rw [hyv]
    obtain ⟨z,hz,_⟩ := oddTerm h0 hr (hf t) hv
    exact ⟨z,hz⟩
  have hv3 : 3 ≤ v := by
    have hne : v≠1 := by
      intro he'
      rw [he',mul_one,←hgt] at hyv
      have := Nat.gcd_le_left Y hx'
      omega
    obtain ⟨s,hs'⟩ := hv
    omega
  have hbound := supported h0 hr hf hx' hy hgt hv hyv k
  apply lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.mul_pos (hf t)
    (show 0<v by omega)) hbound) _)
  rw [hyv]
  exact growthOdd h0 hr hadd (hgt ▸ hg1) hv hv3

/-- Only the larger-to-smaller inclusion of center primes is needed to
exclude a common square class of the two outer products. -/
theorem centerPrime96 {A B X Y : ℕ} (hA : X^2=A+1) (hB : Y^2=B+1)
    (hx : 1<X) (hxy : X<Y) (hs : IsSquare (A*B)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Y ∧ ¬ p ∣ X := by
  by_contra hn
  have hd : Y ∣ X^Y := by
    apply (Nat.factorization_le_iff_dvd (by omega) (pow_ne_zero _ (by omega))).mp
    rw [Nat.factorization_pow]
    intro p
    simp only [Finsupp.smul_apply,smul_eq_mul]
    by_cases hp : p.Prime
    · by_cases d : p ∣ Y
      · have d' : p ∣ X := by by_contra h; exact hn ⟨p,hp,d,h⟩
        exact (Nat.factorization_lt p (by omega : Y≠0)).le.trans
          (Nat.le_mul_of_pos_right _ (hp.factorization_pos_of_dvd (by omega) d'))
      rw [Nat.factorization_eq_zero_of_not_dvd d]
      exact Nat.zero_le _
    rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _
  have bad := centerCube96 hA hB hx hxy hs Y
  rw [Nat.gcd_eq_left hd] at bad
  have hsq : 9 ≤ Y^2 := by nlinarith
  nlinarith only [bad,Nat.mul_le_mul_right Y hsq]

/-- For the original consecutive triples, a square product of the four
outer entries produces a prime of the upper center missing from the gap. -/
theorem outerSquare96 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : IsSquare (x*(x+2)*(y*(y+2)))) :
    ∃ p : ℕ, p.Prime ∧ p ∣ y+1 ∧ ¬ p ∣ y-x := by
  obtain ⟨p,hp,hd,hn⟩ := centerPrime96 (X:=x+1) (Y:=y+1)
    (by ring) (by ring) (by omega) (by omega) hs
  refine ⟨p,hp,hd,?_⟩
  intro h
  exact hn ((Nat.dvd_add_right h).mp (by rwa [show y-x+(x+1)=y+1 by omega]))

end Stage96
