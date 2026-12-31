import PTail67
namespace Stage67
open Stage66
set_option maxHeartbeats 0

def residual21_67 : List (Nat×Nat×Nat×Nat) := [(3,30,5,199),(3,30,5,203),(3,30,5,205),(3,30,5,209),(3,30,5,211),(3,30,5,215),(3,30,5,217),(5,30,5,211),(5,30,5,215),(5,30,5,217),(5,30,5,221),(5,30,5,223),(5,30,5,227),(5,30,5,229),(7,30,5,223),(7,30,5,227),(7,30,5,229),(7,30,5,233),(7,30,5,235),(7,30,5,239),(7,30,5,241)]

def depth67 (b g D : Nat) : Nat := min b (2*((g*D)/(2*b)))
def validD67 (u b g D : Nat) : Bool :=
  decide (u*(b+1)<D ∧ g*D<1000+u*(b+1) ∧ D.gcd 6=1 ∧ D.gcd (b/g)=1)

def checkD67 (u b g D : Nat) : Bool :=
  !validD67 u b g D ||
  (decide ((u=3∨u=5∨u=7) ∧ 0<depth67 b g D ∧ (depth67 b g D)%2=0 ∧
     depth67 b g D≤30 ∧ depth67 b g D≤b ∧ depth67 b g D*b≤g*D) &&
    (decide (g*D-b*u<depth67 b g D*b) || residual21_67.contains (u,b,g,D)))

theorem tableD67 :
    residual66.all (fun r => (List.range 244).all (fun D => checkD67 r.1 r.2.1 r.2.2 D)) = true := by native_decide

theorem finiteProperties67 (u b g D : Nat)
    (hres : (u,b,g)∈residual66) (hD244 : D<244)
    (hD : u*(b+1)<D) (hd : g*D<1000+u*(b+1))
    (hD6 : D.gcd 6=1) (hDB : D.gcd (b/g)=1) :
    let k := depth67 b g D
    ((u=3∨u=5∨u=7) ∧ 0<k ∧ k%2=0 ∧ k≤30 ∧ k≤b ∧ k*b≤g*D) ∧
    (g*D-b*u<k*b ∨ (u,b,g,D)∈residual21_67) := by
  have H := List.all_eq_true.mp tableD67 (u,b,g) hres
  have H1 := List.all_eq_true.mp H D (List.mem_range.mpr hD244)
  have hv : validD67 u b g D=true := by unfold validD67; exact decide_eq_true ⟨hD,hd,hD6,hDB⟩
  change checkD67 u b g D=true at H1
  unfold checkD67 at H1
  rw [hv] at H1
  simpa only [Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] using H1

theorem DMax67 (u b g D : Nat) (hres : (u,b,g)∈residual66)
    (hd : g*D<1000+u*(b+1)) : D<244 := by
  simp [residual66] at hres
  rcases hres with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega

/-- Formal closure of all 83 p-tail exclusions, on the explicit
    104 integer D choices left by the former stage. -/
theorem reduced21_67 (p q a b c d t u g B D : Nat)
    (hp : 970000000000000<p) (hheight : 2^a≤p) (hca : c<a)
    (htu : u≤t) (hbd : b*u≤d) (hg : 0<g)
    (hb : b=g*B) (hd : d=g*D) (hD6 : D.Coprime 6) (hDB : D.Coprime B)
    (hres : (u,b,g)∈residual66) (hD : u*(b+1)<D)
    (hdsmall : d<1000+u*(b+1))
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    (u,b,g,D)∈residual21_67 := by
  have hgB : b/g=B := by rw [hb,mul_comm,Nat.mul_div_cancel _ hg]
  rw [hd] at hdsmall
  have HD := DMax67 u b g D hres hdsmall
  obtain ⟨⟨hu,hk,hke,hk30,hkb,hkd⟩,H⟩ := finiteProperties67 u b g D hres HD hD hdsmall hD6 (by rw [hgB];exact hDB)
  rcases H with hgap|hremain
  · exact False.elim (pTailExcl67 p q a b c d t u (depth67 b g D)
      hp hheight hca htu hu hk (Nat.even_iff.mpr hke) hk30 hkb
      (by rw [hd];exact hkd) hbd (by rw [hd];exact hgap) hx hy)
  · exact hremain

#print axioms Stage67.tableD67
#print axioms Stage67.reduced21_67
end Stage67
