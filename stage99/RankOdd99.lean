import RankProduct98

/-! A relation of the six entries forces proportional valuations away
from 2 on both endpoint pairs. -/
namespace Stage99
open Stage98
set_option maxHeartbeats 1500000

def relation99 (x y : ℕ) : Prop :=
  ∃ a b c d e f a' b' c' d' e' f' : ℕ,
    sixProduct98 x y a b c d e f = sixProduct98 x y a' b' c' d' e' f' ∧
    ¬(a=a' ∧ b=b' ∧ c=c' ∧ d=d' ∧ e=e' ∧ f=f')

def oddPart99 (z : ℕ) := z / 2^z.factorization 2

def proportional99 (a b : ℕ) : Prop :=
  ∃ r s : ℕ, 0<r ∧ 0<s ∧ (oddPart99 a)^r=(oddPart99 b)^s

theorem oddFactor99 (z : ℕ) : 2^z.factorization 2 * oddPart99 z = z :=
  Nat.ordProj_mul_ordCompl_eq_self z 2

theorem oddPos99 {z : ℕ} (hz : 0<z) : 0<oddPart99 z :=
  Nat.ordCompl_pos 2 hz.ne'

theorem oddIsOdd99 {z : ℕ} (hz : 0<z) : ¬2∣oddPart99 z :=
  Nat.not_dvd_ordCompl Nat.prime_two hz.ne'

theorem oddDvd99 (z : ℕ) : oddPart99 z ∣ z :=
  ⟨_,(oddFactor99 z).symm.trans (mul_comm _ _)⟩

theorem oddMul99 (a b : ℕ) : oddPart99 (a*b) = oddPart99 a * oddPart99 b :=
  Nat.ordCompl_mul a b 2

theorem oddPow99 (a b : ℕ) : oddPart99 (a^b) = (oddPart99 a)^b := by
  induction b with
  | zero => simp [oddPart99]
  | succ b ih => rw [pow_succ,oddMul99,ih,pow_succ]

private theorem splitEnds {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (a b e f : ℕ) :
    (oddPart99 x ^ a * oddPart99 y ^ b).Coprime
      (oddPart99 (x+2) ^ e * oddPart99 (y+2) ^ f) := by
  apply Nat.coprime_of_dvd
  intro p hp h0 h2
  have hd : p∣x := (hp.dvd_mul.mp h0).elim
    (fun h => (hp.dvd_of_dvd_pow h).trans (oddDvd99 x))
    (fun h => (hs 0 (by decide) p hp).mpr ((hp.dvd_of_dvd_pow h).trans (oddDvd99 y)))
  have ht : p∣x+2 := (hp.dvd_mul.mp h2).elim
    (fun h => (hp.dvd_of_dvd_pow h).trans (oddDvd99 (x+2)))
    (fun h => (hs 2 (by decide) p hp).mpr ((hp.dvd_of_dvd_pow h).trans (oddDvd99 (y+2))))
  have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((Nat.dvd_add_right hd).mp ht)
  subst p
  exact (hp.dvd_mul.mp h0).elim (fun h => oddIsOdd99 hx (hp.dvd_of_dvd_pow h))
    (fun h => oddIsOdd99 (hx.trans hxy) (hp.dvd_of_dvd_pow h))

private theorem extract {A B C D : ℕ} (ha : 0<A) (h1 : A.Coprime D)
    (h2 : C.Coprime B) (h : A*B=C*D) : A=C ∧ B=D := by
  have e : A=C := Nat.dvd_antisymm
    (h1.dvd_of_dvd_mul_right (by rw [←h]; exact dvd_mul_right _ _))
    (h2.dvd_of_dvd_mul_right (by rw [h]; exact dvd_mul_right _ _))
  subst C
  exact ⟨rfl,Nat.mul_left_cancel ha h⟩

private theorem toProportional {x y a b c d : ℕ} (hx : 0<x) (hy : 0<y)
    (h : oddPart99 x ^ a * oddPart99 y ^ b = oddPart99 x ^ c * oddPart99 y ^ d)
    (h' : (a<c ∧ d<b) ∨ (c<a ∧ b<d)) : proportional99 x y := by
  have hk := oddPos99 hx
  have hl := oddPos99 hy
  have aux {a b c d : ℕ} (he : oddPart99 x ^ a * oddPart99 y ^ b =
      oddPart99 x ^ c * oddPart99 y ^ d) (ha : a<c) (hd : d<b) : proportional99 x y := by
    refine ⟨c-a,b-d,by omega,by omega,?_⟩
    apply Nat.mul_left_cancel (show 0<oddPart99 x^a * oddPart99 y^d by positivity)
    rw [mul_right_comm,←pow_add,Nat.add_sub_of_le ha.le,←he,
      mul_assoc (oddPart99 x^a) (oddPart99 y^d),←pow_add,Nat.add_sub_of_le hd.le]
  rcases h' with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact aux h ha hb
  exact aux h.symm ha hb

theorem relationProportional99 {x y : ℕ} (hx : 0<x) (hxy : x<y)
    (hs : ∀ i : ℕ, i≤2 → same98 (x+i) (y+i)) (hr : relation99 x y) :
    proportional99 x y ∧ proportional99 (x+2) (y+2) := by
  obtain ⟨a,b,c,d,e,f,a',b',c',d',e',f',h,hn⟩ := hr
  obtain ⟨rfl,rfl,ht⟩ := rankAlternative98 hx hxy hs h
  rcases ht with ⟨rfl,rfl,rfl,rfl⟩|⟨h1,h2⟩
  · exact (hn ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩).elim
  have hy := hx.trans hxy
  have hh : x^a*y^b*((x+2)^e*(y+2)^f)=x^a'*y^b'*((x+2)^e'*(y+2)^f') := by
    apply Nat.mul_left_cancel (show 0<(x+1)^c*(y+1)^d by positivity)
    unfold sixProduct98 at h
    convert h using 1 <;> ring
  have he := congrArg oddPart99 hh
  simp only [oddMul99,oddPow99] at he
  have hx' := oddPos99 hx
  have hy' := oddPos99 hy
  obtain ⟨h0,h2'⟩ := extract (by positivity) (splitEnds hx hxy hs a b e' f')
    (splitEnds hx hxy hs a' b' e f) he
  exact ⟨toProportional hx hy h0 h1,toProportional (by omega) (by omega) h2' h2⟩

end Stage99
