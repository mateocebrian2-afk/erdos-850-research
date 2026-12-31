import Core44

namespace Erdos850.N44
set_option maxHeartbeats 1500000

/-- Efficient executable modular exponentiation, with a kernel proof. -/
def mpow (l x n : ℕ) : ℕ :=
  if n=0 then 1%l else
    let r := mpow l x (n/2)
    if n%2=0 then (r*r)%l else ((r*r)%l*(x%l))%l
termination_by n
decreasing_by omega

theorem mpow_correct (l x n : ℕ) : mpow l x n = x^n%l := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [mpow]
    split
    · simp_all
    · rename_i hn
      have h := ih (n/2) (by omega)
      rw [h]
      split
      · rename_i he
        have hn' : n=n/2+n/2 := by omega
        rw [←Nat.mul_mod,←pow_add,←hn']
      · rename_i he
        have hn' : n=n/2+n/2+1 := by omega
        have H0 : (x^(n/2)%l)*(x^(n/2)%l) ≡ x^(n/2)*x^(n/2) [MOD l] :=
          (Nat.mod_modEq (x^(n/2)) l).mul (Nat.mod_modEq (x^(n/2)) l)
        have H : ((x^(n/2)%l)*(x^(n/2)%l))%l ≡ x^(n/2)*x^(n/2) [MOD l] :=
          (Nat.mod_modEq ((x^(n/2)%l)*(x^(n/2)%l)) l).trans H0
        have H' := H.mul (Nat.mod_modEq x l)
        rw [←pow_add,←pow_succ,←hn'] at H'
        exact H'

structure Table where
  l : ℕ
  R : ℕ
  S : ℕ
  u : ℕ
  Y : Array ℕ
  X : Array ℕ
  W : Array ℕ

def table (R S u l : ℕ) : Table :=
  ⟨l,R,S,u,
   (Array.range l).map (fun y => mpow l y (R%(l-1))),
   (Array.range l).map (fun x => mpow l x (S%(l-1))),
   (Array.range l).map (fun x => mpow l (x+1) u)⟩

def localOK (T : Table) (j e : ℕ) : Bool :=
  let l := T.l
  let v := mpow l 3 (e%(l-1))
  let w := mpow l 2 (j%(l-1))
  (List.range (l-2)).any fun i =>
    let x := i+1
    let y := (v*T.W[x]!+(l-1))%l
    y != 0 && T.Y[y]! == (w*T.X[x]!)%l

theorem localOK_sound {p q a b c d t u R S l J e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hl : l.Prime) (h3 : 3<l)
    (hlp : l<p) (hlq : l<q) (htu : u≤t)
    (H1 : 2^a*p^b+1=3*q) (H2 : 2^c*p^d+1=3^t*q^u)
    (hs : b*S ≡ d*R [MOD l-1]) (hj : J+S*a ≡ R*c [MOD l-1])
    (he : e ≡ t-u [MOD l-1]) :
    localOK (table R S u l) J e = true := by
  obtain ⟨x,hx,hxl,y0,hy⟩ := projLocal hp hq hl h3 hlp hlq htu H1 H2 hs hj he
  let y := (3^e*(x+1)^u+(l-1))%l
  have hy0 : 0<y := y0
  have hyl : y<l := Nat.mod_lt _ hl.pos
  have h2 : ¬l∣2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h3' : ¬l∣3 := Nat.not_dvd_of_pos_of_lt (by decide) h3
  have hxx : ¬l∣x := Nat.not_dvd_of_pos_of_lt hx (by omega)
  have hyy : ¬l∣y := Nat.not_dvd_of_pos_of_lt hy0 hyl
  have hv : mpow l 3 (e%(l-1)) ≡ 3^e [MOD l] := by
    rw [mpow_correct]
    exact (Nat.mod_modEq _ l).trans (powerResidue hl h3' (Nat.mod_modEq _ _))
  have hw : mpow l 2 (J%(l-1)) ≡ 2^J [MOD l] := by
    rw [mpow_correct]
    exact (Nat.mod_modEq _ l).trans (powerResidue hl h2 (Nat.mod_modEq _ _))
  have hy' : mpow l y (R%(l-1)) ≡ y^R [MOD l] := by
    rw [mpow_correct]
    exact (Nat.mod_modEq _ l).trans (powerResidue hl hyy (Nat.mod_modEq _ _))
  have hx' : mpow l x (S%(l-1)) ≡ x^S [MOD l] := by
    rw [mpow_correct]
    exact (Nat.mod_modEq _ l).trans (powerResidue hl hxx (Nat.mod_modEq _ _))
  have hxlt : x<l := by omega
  have Y : (mpow l 3 (e%(l-1)) * mpow l (x+1) u + (l-1))%l = y := by
    rw [mpow_correct l (x+1) u]
    exact (hv.mul (Nat.mod_modEq _ _)).add_right _
  have E : mpow l y (R%(l-1)) =
      (mpow l 2 (J%(l-1)) * mpow l x (S%(l-1)))%l := by
    apply Nat.ModEq.eq_of_lt_of_lt
    · exact hy'.trans (hy.trans ((hw.mul hx').symm.trans (Nat.mod_modEq _ _).symm))
    · rw [mpow_correct]; exact Nat.mod_lt _ hl.pos
    · exact Nat.mod_lt _ hl.pos
  unfold localOK
  simp only [table]
  apply List.any_eq_true.mpr
  refine ⟨x-1,List.mem_range.mpr (by omega),?_⟩
  have hx'': x-1+1=x := by omega
  rw [hx'']
  have wEq : ((Array.range l).map (fun x => mpow l (x+1) u))[x]! = mpow l (x+1) u := by
    rw [getElem!_pos _ _ (by simpa using hxlt)]
    simp
  rw [wEq,Y]
  have yEq : ((Array.range l).map (fun y => mpow l y (R%(l-1))))[y]! = mpow l y (R%(l-1)) := by
    rw [getElem!_pos _ _ (by simpa using hyl)]
    simp
  have xEq : ((Array.range l).map (fun x => mpow l x (S%(l-1))))[x]! = mpow l x (S%(l-1)) := by
    rw [getElem!_pos _ _ (by simpa using hxlt)]
    simp
  rw [yEq,xEq,E]
  simp [hy0.ne']

/-- Coprimality of the projective determinant coordinate is inherited
    from the primitive exponent pairs. -/
theorem primitiveJ {a b c d R S M J : ℕ}
    (hab : a.Coprime b) (hcd : c.Coprime d) (hRS : R.Coprime S)
    (hs : b*S ≡ d*R [MOD M]) (hj : J+S*a ≡ R*c [MOD M]) :
    J.Coprime (M.gcd (R*S)) := by
  apply Nat.coprime_of_dvd
  intro l hl hlj hld
  have hlm := hld.trans (Nat.gcd_dvd_left _ _)
  have hj' : l ∣ S*a ↔ l ∣ R*c := (Nat.dvd_add_iff_right hlj).trans (hj.dvd_iff hlm)
  rcases hl.dvd_mul.mp (hld.trans (Nat.gcd_dvd_right _ _)) with h|h
  · have hh := hj'.mpr (dvd_mul_of_dvd_left h c)
    have hS := hl.coprime_iff_not_dvd.mp (hRS.of_dvd_left h)
    have hb := (hs.dvd_iff hlm).mpr (dvd_mul_of_dvd_right h d)
    have hla := (hl.dvd_mul.mp hh).resolve_left hS
    have hlb := (hl.dvd_mul.mp hb).resolve_right hS
    exact hl.coprime_iff_not_dvd.mp (hab.of_dvd_left hla) hlb
  · have hh := hj'.mp (dvd_mul_of_dvd_left h a)
    have hR := hl.coprime_iff_not_dvd.mp (hRS.symm.of_dvd_left h)
    have hd := (hs.dvd_iff hlm).mp (dvd_mul_of_dvd_right h b)
    have hlc := (hl.dvd_mul.mp hh).resolve_left hR
    have hld' := (hl.dvd_mul.mp hd).resolve_right hR
    exact hl.coprime_iff_not_dvd.mp (hcd.of_dvd_left hlc) hld'

/-- The levels are chosen adaptively; a local prime is introduced only
    when its period divides the running modulus. -/
def Plan := List (ℕ × List ℕ)
def plan : Plan :=
  [(8,[5]),(2,[17]),(3,[7,13]),(7,[29,43,113,337]),
    (3,[19,37,73,127,1009]),
    (5,[11,31,41,61,71,181,211,241,281,421,631,2521]),
    (3,[109,271,379,433,541,757,2161,7561,15121]),
    (2,[97,673,2017,3361,30241]),(2,[193,449,577,8641,12097,20161]),
    (11,[23,67,89,199,331,353,397,463,617,661,881,991,1321,2113,2311,
      2377,2971,3169,3697,4159,4621,5281,6337,7393,8317,9241,16633,18481,19009,23761])]

def good (R S u m j e : ℕ) : Bool :=
  j.gcd (m.gcd R) == 1 && j.gcd (m.gcd S) == 1 &&
  e%(m.gcd 8) == 0 && e.gcd (m.gcd u) == 1

abbrev Prepared := List (ℕ × List Table)
def prepare (R S u : ℕ) (ps : Plan) : Prepared :=
  ps.map fun (k,ls) => (k,ls.map (table R S u))

def walk (R S u : ℕ) : Prepared → ℕ → ℕ → ℕ → Bool
  | [],_,_,_ => true
  | (k,ls)::rest,m,j,e =>
    let n := m*k
    (List.range k).any fun i =>
      (List.range k).any fun z =>
        let j' := j+i*m
        let e' := e+z*m
        good R S u n j' e' &&
        ls.all (fun l => localOK l j' e') &&
        walk R S u rest n j' e'

def sieve (R S u : ℕ) (ps : Plan) : Bool :=
  walk R S u (prepare R S u ps) 1 0 0

def valid (M p q : ℕ) : Plan → ℕ → Prop
 | [],m => m∣M
 | (k,ls)::rest,m => 0<k ∧ m*k∣M ∧
     (∀ l∈ls, l.Prime ∧ 3<l ∧ l<p ∧ l<q ∧ l-1∣m*k) ∧ valid M p q rest (m*k)

theorem liftDigit {J m k : ℕ} (hm : 0<m) (hk : 0<k) :
    ∃ i<k, J%(m*k)=J%m+i*m := by
  let r := J%(m*k)
  have hr : r<m*k := Nat.mod_lt _ (Nat.mul_pos hm hk)
  have hrr : r%m=J%m := Nat.mod_mod_of_dvd _ (dvd_mul_right m k)
  refine ⟨r/m, (Nat.div_lt_iff_lt_mul hm).mpr (by rwa [mul_comm]),?_⟩
  rw [←hrr]
  exact (Nat.mod_add_div r m).symm.trans (by rw [mul_comm])

/-- Every solution survives each digit lift of each level. -/
theorem walk_sound {R S u M p q J E : ℕ} (ps : Plan) (m : ℕ) (hm : 0<m)
    (hv : valid M p q ps m)
    (hg : ∀ n, n∣M → good R S u n (J%n) (E%n)=true)
    (hl : ∀ n l, n∣M → l.Prime → 3<l → l<p → l<q → l-1∣n →
      localOK (table R S u l) (J%n) (E%n)=true) :
    walk R S u (prepare R S u ps) m (J%m) (E%m)=true := by
  induction ps generalizing m with
  | nil => rfl
  | cons st rest ih =>
    rcases st with ⟨k,ls⟩
    obtain ⟨hk,hn,hs,hrest⟩ := hv
    obtain ⟨i,hi,hij⟩ := liftDigit (J:=J) hm hk
    obtain ⟨z,hz,hez⟩ := liftDigit (J:=E) hm hk
    change ((List.range k).any fun i =>
      (List.range k).any fun z =>
        good R S u (m*k) (J%m+i*m) (E%m+z*m) &&
        (ls.map (table R S u)).all (fun l => localOK l (J%m+i*m) (E%m+z*m)) &&
        walk R S u (prepare R S u rest) (m*k) (J%m+i*m) (E%m+z*m)) = true
    apply List.any_eq_true.mpr
    refine ⟨i,List.mem_range.mpr hi,List.any_eq_true.mpr ⟨z,List.mem_range.mpr hz,?_⟩⟩
    rw [←hij,←hez, hg _ hn, ih _ (Nat.mul_pos hm hk) hrest]
    simp only [Bool.true_and,Bool.and_true,List.all_map,List.all_eq_true]
    intro l hmem
    obtain ⟨hp,h3,hp',hq',hd⟩ := hs l hmem
    exact hl _ _ hn hp h3 hp' hq' hd

end Erdos850.N44
#print axioms Erdos850.N44.mpow_correct
#print axioms Erdos850.N44.walk_sound
