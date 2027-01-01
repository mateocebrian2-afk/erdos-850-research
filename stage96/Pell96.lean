import Split96
import Gap95

/-! Simultaneous Pell descent without a choice of fundamental solution.
    The gcd of two Pell radicands in the same square class is a Pell radicand. -/
namespace Stage96
set_option maxHeartbeats 1600000

def seq96 (W g : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | k+1 =>
    let (c,s) := seq96 W g k
    (W*c+g*s,c+W*s)

def cos96 (W g k : ℕ) := (seq96 W g k).1
def sin96 (W g k : ℕ) := (seq96 W g k).2

@[simp] theorem cosZero96 (W g : ℕ) : cos96 W g 0 = 1 := rfl
@[simp] theorem sinZero96 (W g : ℕ) : sin96 W g 0 = 0 := rfl
theorem cosSucc96 (W g k : ℕ) :
    cos96 W g (k+1) = W*cos96 W g k + g*sin96 W g k := rfl
theorem sinSucc96 (W g k : ℕ) :
    sin96 W g (k+1) = cos96 W g k + W*sin96 W g k := rfl
@[simp] theorem cosOne96 (W g : ℕ) : cos96 W g 1 = W := by
  rw [cosSucc96]; simp
@[simp] theorem sinOne96 (W g : ℕ) : sin96 W g 1 = 1 := by
  rw [sinSucc96]; simp

theorem addition96 (W g i j : ℕ) :
    cos96 W g (i+j) = cos96 W g i*cos96 W g j + g*sin96 W g i*sin96 W g j ∧
    sin96 W g (i+j) = cos96 W g i*sin96 W g j + sin96 W g i*cos96 W g j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [←add_assoc,cosSucc96 W g (i+j),sinSucc96 W g (i+j),ih.1,ih.2,cosSucc96,sinSucc96]
    constructor <;> ring

theorem norm96 {W g : ℕ} (hg : W^2=g+1) (k : ℕ) :
    (cos96 W g k)^2 = g*(sin96 W g k)^2+1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [cosSucc96,sinSucc96]
    nlinarith only [ih,congrArg (· * (cos96 W g k)^2) hg,
      congrArg (· * (g*(sin96 W g k)^2)) hg]

private theorem step {X Y g a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hx : X^2=g*a^2+1) (hy : Y^2=g*b^2+1) :
    ∃ Z c : ℕ, 0 < c ∧ c < b ∧ Z^2=g*c^2+1 ∧ Y=X*Z+g*a*c ∧ b=a*Z+X*c := by
  have h1 : g*a*b < X*Y := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow X Y, hx, hy]
    nlinarith only [Nat.zero_le (g*a^2), Nat.zero_le (g*b^2)]
  have h2 : Y*a < X*b := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow,mul_pow,hx,hy]
    nlinarith only [Nat.pow_lt_pow_left hab (by decide : 2 ≠ 0)]
  let Z := X*Y-g*a*b
  let c := X*b-Y*a
  have hz : Z + g*a*b = X*Y := Nat.sub_add_cancel h1.le
  have hc : c + Y*a = X*b := Nat.sub_add_cancel h2.le
  have hZ : 0 < Z := Nat.sub_pos_of_lt h1
  have hc' : 0 < c := Nat.sub_pos_of_lt h2
  have hb : b = a*Z+X*c := by
    nlinarith only [congrArg (a*·) hz,congrArg (X*·) hc,congrArg (·*b) hx]
  have hY : Y = X*Z+g*a*c := by
    nlinarith only [congrArg (X*·) hz,congrArg (g*a*·) hc,congrArg (·*Y) hx]
  have hx' : 0 < X := by nlinarith
  have hcb : c < b := by
    rw [hb]
    exact (Nat.le_mul_of_pos_left c hx').trans_lt (by have := Nat.mul_pos ha hZ; omega)
  refine ⟨Z,c,hc',hcb,?_,hY,hb⟩
  rw [hY,hb] at hy
  nlinarith only [hy,congrArg (· * Z^2) hx,congrArg (· * (g*c^2)) hx]

theorem pellPowers96 {W X g a : ℕ} (_hw : 1<W) (hg : W^2=g+1) (ha : X^2=g*a^2+1) :
    ∃ k, X = cos96 W g k ∧ a = sin96 W g k := by
  induction a using Nat.strong_induction_on generalizing X with
  | h a ih =>
    rcases (show a = 0 ∨ a = 1 ∨ 1 < a by omega) with e|e|e
    · subst a
      refine ⟨0,?_,rfl⟩
      simp only [cosZero96]
      nlinarith
    · subst a
      refine ⟨1,?_,(sinOne96 W g).symm⟩
      rw [cosOne96]
      apply Nat.mul_self_inj.mp
      nlinarith
    obtain ⟨Z,c,_,hc,hz,hX,hA⟩ := step (by decide : 0<1) e
      (show W^2=g*1^2+1 by simpa using hg) ha
    obtain ⟨k,h1,h2⟩ := ih c hc hz
    refine ⟨k+1,?_,?_⟩
    · rw [cosSucc96,←h1,←h2,hX,mul_one]
    rw [sinSucc96,←h1,←h2]
    simpa only [one_mul] using hA

private theorem descent {g l : ℕ} (X Y a b : ℕ) (hl : a+b=l)
    (ha : 0<a) (hb : 0<b) (hx : X^2=g*a^2+1) (hy : Y^2=g*b^2+1)
    (hc : Nat.Coprime a b) : ∃ W : ℕ, W^2=g+1 := by
  induction l using Nat.strong_induction_on generalizing X Y a b with
  | h l ih =>
    have reduce {u v A B : ℕ} (hu : 0<u) (huv : u<v) (h : u+v=l)
        (hA : A^2=g*u^2+1) (hB : B^2=g*v^2+1) (hcp : Nat.Coprime u v) :
        ∃ W : ℕ, W^2=g+1 := by
      obtain ⟨Z,c,hc,hcv,hz,_,he⟩ := step hu huv hA hB
      apply ih (u+c) (by omega) A Z u c rfl hu hc hA hz
      apply Nat.coprime_of_dvd
      intro p hp hpu hpc
      have hpv : p ∣ v := by
        rw [he]
        exact dvd_add (dvd_mul_of_dvd_left hpu _) (dvd_mul_of_dvd_right hpc _)
      exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hcp hpu hpv)
    rcases lt_trichotomy a b with h|h|h
    · exact reduce ha h hl hx hy hc
    · subst b
      have he := (Nat.coprime_self a).mp hc
      exact ⟨X, by simpa [he] using hx⟩
    exact reduce hb h (by omega) hy hx hc.symm

theorem commonPell96 {A B X Y : ℕ} (hA : X^2=A+1) (hB : Y^2=B+1)
    (hx : 1<X) (hxy : X<Y) (hs : IsSquare (A*B)) :
    ∃ W : ℕ, 1 < W ∧ W ≤ X ∧ W^2 = Nat.gcd A B + 1 := by
  have ha : 0<A := by nlinarith
  have hb : 0<B := by nlinarith
  obtain ⟨a,b,ea,eb,hc⟩ := splitSquares96 ha hb hs
  have hau : 0<a := by by_contra! h; simp [show a=0 by omega] at ea; omega
  have hbu : 0<b := by by_contra! h; simp [show b=0 by omega] at eb; omega
  rw [ea] at hA
  rw [eb] at hB
  obtain ⟨W,hw⟩ := descent X Y a b rfl hau hbu hA hB hc
  have hg := Nat.gcd_pos_of_pos_left B ha
  have hga := Nat.le_mul_of_pos_right (Nat.gcd A B) (pow_pos hau 2)
  exact ⟨W,by nlinarith,by nlinarith,hw⟩

end Stage96
