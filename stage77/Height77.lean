import CasesMedium77
import CasesUpper77
import CasesSix77
import Growth77
namespace Stage77
open Cubic850 Stage75 Stage76
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 8000

/-- All values are multiplied by 100. Only multiples of six and
    odd u in [3,15] occur in the applied theorem. -/
def bound77 (b u : ℕ) : ℕ :=
  if b=6 then
    match u with
    | 3 => 405
    | 5 => 437
    | 7 => 460
    | 9 => 476
    | 11 => 421
    | _ => 500
  else if b=12 then (if u=3 then 900 else 1000)
  else if b=18 then (if u=5 then 1500 else 1600)
  else if b<72 then 100*(b-1) else 100*b

theorem hundred77 {p X e : ℕ} (h : p^e < X) : p^(100*e)<X^100 := by
  rw [Nat.mul_comm,pow_mul]
  exact Nat.pow_lt_pow_left h (by decide)

theorem row6 {p q a c d t u r : ℕ}
    (h : (p,q,a,6,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15) :
    p^(bound77 6 u) < (2^a)^100 := by
  obtain ⟨_,_,_,_,H⟩ := inputs75 h hca hu15
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact lt_of_not_ge (case6u3 h hpmin hca)
  · exact lt_of_not_ge (case6u5 h hpmin hca)
  · exact lt_of_not_ge (case6u7 h hpmin hca)
  · exact lt_of_not_ge (case6u9 h hpmin hca)
  · exact lt_of_not_ge (case6u11 h hpmin hca)
  · exact hundred77 (e:=5) (lt_of_not_ge (case6u13 h hpmin hca))
  · exact hundred77 (e:=5) (lt_of_not_ge (case6u15 h hpmin hca))

theorem row12 {p q a c d t u r : ℕ}
    (h : (p,q,a,12,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15) :
    p^(bound77 12 u) < (2^a)^100 := by
  obtain ⟨_,_,_,_,H⟩ := inputs75 h hca hu15
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hundred77 (e:=9) (lt_of_not_ge (case12u3 h hpmin hca))
  · exact hundred77 (e:=10) (lt_of_not_ge (case12u5 h hpmin hca))
  · exact hundred77 (e:=10) (lt_of_not_ge (case12u7 h hpmin hca))
  · exact hundred77 (e:=10) (lt_of_not_ge (case12u9 h hpmin hca))
  · exact hundred77 (e:=10) (lt_of_not_ge (case12u11 h hpmin hca))
  · exact hundred77 (e:=10) (lt_of_not_ge (case12u13 h hpmin hca))
  · exact hundred77 (e:=10) (lt_of_not_ge (case12u15 h hpmin hca))

theorem row18 {p q a c d t u r : ℕ}
    (h : (p,q,a,18,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15) :
    p^(bound77 18 u) < (2^a)^100 := by
  obtain ⟨_,_,_,_,H⟩ := inputs75 h hca hu15
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hundred77 (e:=16) (lt_of_not_ge (case18u3 h hpmin hca))
  · exact hundred77 (e:=15) (lt_of_not_ge (case18u5 h hpmin hca))
  · exact hundred77 (e:=16) (lt_of_not_ge (case18u7 h hpmin hca))
  · exact hundred77 (e:=16) (lt_of_not_ge (case18u9 h hpmin hca))
  · exact hundred77 (e:=16) (lt_of_not_ge (case18u11 h hpmin hca))
  · exact hundred77 (e:=16) (lt_of_not_ge (case18u13 h hpmin hca))
  · exact hundred77 (e:=16) (lt_of_not_ge (case18u15 h hpmin hca))

theorem row24 {p q a c d t u r : ℕ}
    (h : (p,q,a,24,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15) :
    p^(bound77 24 u) < (2^a)^100 := by
  obtain ⟨_,_,_,_,H⟩ := inputs75 h hca hu15
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hundred77 (e:=23) (lt_of_not_ge (case24u3 h hpmin hca))
  · exact hundred77 (e:=23) (lt_of_not_ge (case24u5 h hpmin hca))
  · exact hundred77 (e:=23) (lt_of_not_ge (case24u7 h hpmin hca))
  · exact hundred77 (e:=23) (lt_of_not_ge (case24u9 h hpmin hca))
  · exact hundred77 (e:=23) (lt_of_not_ge (case24u11 h hpmin hca))
  · exact hundred77 (e:=23) (lt_of_not_ge (case24u13 h hpmin hca))
  · exact hundred77 (e:=23) (lt_of_not_ge (case24u15 h hpmin hca))

theorem row30 {p q a c d t u r : ℕ}
    (h : (p,q,a,30,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15) :
    p^(bound77 30 u) < (2^a)^100 := by
  obtain ⟨_,_,_,_,H⟩ := inputs75 h hca hu15
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hundred77 (e:=29) (lt_of_not_ge (case30u3 h hpmin hca))
  · exact hundred77 (e:=29) (lt_of_not_ge (case30u5 h hpmin hca))
  · exact hundred77 (e:=29) (lt_of_not_ge (case30u7 h hpmin hca))
  · exact hundred77 (e:=29) (lt_of_not_ge (case30u9 h hpmin hca))
  · exact hundred77 (e:=29) (lt_of_not_ge (case30u11 h hpmin hca))
  · exact hundred77 (e:=29) (lt_of_not_ge (case30u13 h hpmin hca))
  · exact hundred77 (e:=29) (lt_of_not_ge (case30u15 h hpmin hca))

theorem row36 {p q a c d t u r : ℕ}
    (h : (p,q,a,36,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15) :
    p^(bound77 36 u) < (2^a)^100 := by
  obtain ⟨_,_,_,_,H⟩ := inputs75 h hca hu15
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hundred77 (e:=35) (lt_of_not_ge (case36u3 h hpmin hca))
  · exact hundred77 (e:=35) (lt_of_not_ge (case36u5 h hpmin hca))
  · exact hundred77 (e:=35) (lt_of_not_ge (case36u7 h hpmin hca))
  · exact hundred77 (e:=35) (lt_of_not_ge (case36u9 h hpmin hca))
  · exact hundred77 (e:=35) (lt_of_not_ge (case36u11 h hpmin hca))
  · exact hundred77 (e:=35) (lt_of_not_ge (case36u13 h hpmin hca))
  · exact hundred77 (e:=35) (lt_of_not_ge (case36u15 h hpmin hca))

theorem row42 {p q a c d t u r : ℕ}
    (h : (p,q,a,42,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15) :
    p^(bound77 42 u) < (2^a)^100 := by
  obtain ⟨_,_,_,_,H⟩ := inputs75 h hca hu15
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hundred77 (e:=41) (lt_of_not_ge (case42u3 h hpmin hca))
  · exact hundred77 (e:=41) (lt_of_not_ge (case42u5 h hpmin hca))
  · exact hundred77 (e:=41) (lt_of_not_ge (case42u7 h hpmin hca))
  · exact hundred77 (e:=41) (lt_of_not_ge (case42u9 h hpmin hca))
  · exact hundred77 (e:=41) (lt_of_not_ge (case42u11 h hpmin hca))
  · exact hundred77 (e:=41) (lt_of_not_ge (case42u13 h hpmin hca))
  · exact hundred77 (e:=41) (lt_of_not_ge (case42u15 h hpmin hca))

theorem row48 {p q a c d t u r : ℕ}
    (h : (p,q,a,48,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15) :
    p^(bound77 48 u) < (2^a)^100 := by
  obtain ⟨_,_,_,_,H⟩ := inputs75 h hca hu15
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hundred77 (e:=47) (lt_of_not_ge (case48u3 h hpmin hca))
  · exact hundred77 (e:=47) (lt_of_not_ge (case48u5 h hpmin hca))
  · exact hundred77 (e:=47) (lt_of_not_ge (case48u7 h hpmin hca))
  · exact hundred77 (e:=47) (lt_of_not_ge (case48u9 h hpmin hca))
  · exact hundred77 (e:=47) (lt_of_not_ge (case48u11 h hpmin hca))
  · exact hundred77 (e:=47) (lt_of_not_ge (case48u13 h hpmin hca))
  · exact hundred77 (e:=47) (lt_of_not_ge (case48u15 h hpmin hca))

theorem row54 {p q a c d t u r : ℕ}
    (h : (p,q,a,54,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15) :
    p^(bound77 54 u) < (2^a)^100 := by
  obtain ⟨_,_,_,_,H⟩ := inputs75 h hca hu15
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hundred77 (e:=53) (lt_of_not_ge (case54u3 h hpmin hca))
  · exact hundred77 (e:=53) (lt_of_not_ge (case54u5 h hpmin hca))
  · exact hundred77 (e:=53) (lt_of_not_ge (case54u7 h hpmin hca))
  · exact hundred77 (e:=53) (lt_of_not_ge (case54u9 h hpmin hca))
  · exact hundred77 (e:=53) (lt_of_not_ge (case54u11 h hpmin hca))
  · exact hundred77 (e:=53) (lt_of_not_ge (case54u13 h hpmin hca))
  · exact hundred77 (e:=53) (lt_of_not_ge (case54u15 h hpmin hca))

theorem row60 {p q a c d t u r : ℕ}
    (h : (p,q,a,60,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15) :
    p^(bound77 60 u) < (2^a)^100 := by
  obtain ⟨_,_,_,_,H⟩ := inputs75 h hca hu15
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hundred77 (e:=59) (lt_of_not_ge (case60u3 h hpmin hca))
  · exact hundred77 (e:=59) (lt_of_not_ge (case60u5 h hpmin hca))
  · exact hundred77 (e:=59) (lt_of_not_ge (case60u7 h hpmin hca))
  · exact hundred77 (e:=59) (lt_of_not_ge (case60u9 h hpmin hca))
  · exact hundred77 (e:=59) (lt_of_not_ge (case60u11 h hpmin hca))
  · exact hundred77 (e:=59) (lt_of_not_ge (case60u13 h hpmin hca))
  · exact hundred77 (e:=59) (lt_of_not_ge (case60u15 h hpmin hca))

theorem row66 {p q a c d t u r : ℕ}
    (h : (p,q,a,66,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15) :
    p^(bound77 66 u) < (2^a)^100 := by
  obtain ⟨_,_,_,_,H⟩ := inputs75 h hca hu15
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hundred77 (e:=65) (lt_of_not_ge (case66u3 h hpmin hca))
  · exact hundred77 (e:=65) (lt_of_not_ge (case66u5 h hpmin hca))
  · exact hundred77 (e:=65) (lt_of_not_ge (case66u7 h hpmin hca))
  · exact hundred77 (e:=65) (lt_of_not_ge (case66u9 h hpmin hca))
  · exact hundred77 (e:=65) (lt_of_not_ge (case66u11 h hpmin hca))
  · exact hundred77 (e:=65) (lt_of_not_ge (case66u13 h hpmin hca))
  · exact hundred77 (e:=65) (lt_of_not_ge (case66u15 h hpmin hca))

theorem height77 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15) :
    p^(bound77 b u) < (2^a)^100 := by
  by_cases hb : 72≤b
  · rw [show bound77 b u=100*b by unfold bound77; split_ifs <;> omega]
    exact hundred77 (highBinary77 h hpmin hca hu15 hb)
  obtain ⟨h6,hb0,_⟩ := inputs75 h hca hu15
  have B : b=6 ∨ b=12 ∨ b=18 ∨ b=24 ∨ b=30 ∨ b=36 ∨ b=42 ∨ b=48 ∨ b=54 ∨ b=60 ∨ b=66 := by omega
  rcases B with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row6 h hpmin hca hu15
  · exact row12 h hpmin hca hu15
  · exact row18 h hpmin hca hu15
  · exact row24 h hpmin hca hu15
  · exact row30 h hpmin hca hu15
  · exact row36 h hpmin hca hu15
  · exact row42 h hpmin hca hu15
  · exact row48 h hpmin hca hu15
  · exact row54 h hpmin hca hu15
  · exact row60 h hpmin hca hu15
  · exact row66 h hpmin hca hu15

end Stage77
#print axioms Stage77.height77
