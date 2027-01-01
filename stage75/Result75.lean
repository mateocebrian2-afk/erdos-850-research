import Exponent75
import Panels75
import Small75
import Sharp75
namespace Stage75
open Cubic850
set_option maxHeartbeats 3000000

def remaining75 : List ℕ :=
  [119,121,125,127,131,133,137,139,143,145,149,151]

theorem length75 : remaining75.length=12 := by decide +kernel

theorem candidates75 {d : ℕ} (hl : 119≤d) (hu : d<153) (hd : d%6=1 ∨ d%6=5) :
    d ∈ remaining75 := by
  simp only [remaining75,List.mem_cons,List.mem_nil_iff,or_false]
  omega

theorem inputs75 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hca : c<a) (hu15 : u≤15) :
    6∣b ∧ 0<b ∧ (u+2)*b<d ∧ (d%6=1 ∨ d%6=5) ∧
    (u=3 ∨ u=5 ∨ u=7 ∨ u=9 ∨ u=11 ∨ u=13 ∨ u=15) := by
  obtain ⟨hp,hq,h5,h11,ha,hc,h6,hb,hd,hr,hu,ho,ht,hx,hy⟩ := h
  have H := (extremosFuertes21 hp hq h5 h11 ha hc h6 hb hd hr hu ho ht hx hy hca).2.1
  obtain ⟨_,_,_,_,hd6,_⟩ :=
    positive_core hp hq h5 h11 ha hc h6 hb (by omega) hr hu ho ht hx hy
  exact ⟨h6,hb,H,hd6,by have := Nat.odd_iff.mp ho; omega⟩

theorem excludeLarge75 {p q a m c d t u r : ℕ}
    (h : (p,q,a,6*m,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15)
    (hh : 2^a≤p^(4*m)) (hm : 3≤m) : False := by
  obtain ⟨_,_,hl,_,hu⟩ := inputs75 h hca hu15
  have hcap := sharp75 h hpmin hh
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact panel0u3 h hpmin hca hh hm hl (by omega)
  · exact panel0u5 h hpmin hca hh hm hl (by omega)
  · exact panel0u7 h hpmin hca hh hm hl (by omega)
  · exact panel0u9 h hpmin hca hh hm hl (by omega)
  · exact panel0u11 h hpmin hca hh hm hl (by omega)
  · exact panel0u13 h hpmin hca hh hm hl (by omega)
  · exact panel0u15 h hpmin hca hh hm hl (by omega)

theorem excludeTwelve75 {p q a c d t u r : ℕ}
    (h : (p,q,a,12,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15)
    (hh : 2^a≤p^8) : False := by
  obtain ⟨_,_,hl,hd,hu⟩ := inputs75 h hca hu15
  have hcap := sharp75 h hpmin hh
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact panel2u3 h hpmin hca hh hl (cap12u3 h hpmin hca hh) hd
  · exact panel2u5 h hpmin hca hh hl (by omega) hd
  · exact panel2u7 h hpmin hca hh hl (by omega) hd
  · exact panel2u9 h hpmin hca hh hl (by omega) hd
  · exact panel2u11 h hpmin hca hh hl (by omega) hd
  · exact panel2u13 h hpmin hca hh hl (by omega) hd
  · exact panel2u15 h hpmin hca hh hl (by omega) hd

theorem restrictSix75 {p q a c d t u r : ℕ}
    (h : (p,q,a,6,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15)
    (hh : 2^a≤p^4) : u=3 ∧ d ∈ remaining75 := by
  obtain ⟨_,_,hl,hd,hu⟩ := inputs75 h hca hu15
  have hcap := sharp75 h hpmin hh
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨rfl,candidates75 (panel1u3 h hpmin hca hh hl (cap6u3 h hpmin hca hh) hd) (cap6u3 h hpmin hca hh) hd⟩
  · exact (panel1u5 h hpmin hca hh hl (cap6u5 h hpmin hca hh) hd).elim
  · exact (panel1u7 h hpmin hca hh hl (cap6u7 h hpmin hca hh) hd).elim
  · exact (panel1u9 h hpmin hca hh hl (by omega) hd).elim
  · exact (panel1u11 h hpmin hca hh hl (by omega) hd).elim
  · exact (panel1u13 h hpmin hca hh hl (by omega) hd).elim
  · exact (panel1u15 h hpmin hca hh hl (by omega) hd).elim

/-- The enlarged height sector leaves only twelve possible d, all for
    b=6 and u=3. No assertions of existence are made. -/
theorem frontier75 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15)
    (hheight : 2^a≤p^(2*b/3)) :
    b=6 ∧ u=3 ∧ d ∈ remaining75 ∧ p^3 < 2^a := by
  obtain ⟨h6,hb,_⟩ := inputs75 h hca hu15
  obtain ⟨m,rfl⟩ := h6
  rw [show 2*(6*m)/3=4*m by omega] at hheight
  by_cases hm : 3≤m
  · exact (excludeLarge75 h hpmin hca hu15 hheight hm).elim
  have H : m=1 ∨ m=2 := by omega
  rcases H with rfl|rfl
  · obtain ⟨hu,hd⟩ := restrictSix75 h hpmin hca hu15 hheight
    exact ⟨rfl,hu,hd,inverse75 h hpmin hca hu15⟩
  · exact (excludeTwelve75 h hpmin hca hu15 hheight).elim

theorem upperSector75 {p q a b c d t u r : ℕ}
    (h : (p,q,a,b,c,d,t,u,r) ∈ Family850)
    (hpmin : 970000000000000<p) (hca : c<a) (hu15 : u≤15)
    (hne : b≠6 ∨ u≠3 ∨ d ∉ remaining75) :
    p^(2*b/3) < 2^a ∧ (250*u+294)*b < 150*d := by
  have He : p^(2*b/3) < 2^a := by
    by_contra! hh
    obtain ⟨hb,hu,hd,_⟩ := frontier75 h hpmin hca hu15 hh
    exact hne.elim (· hb) fun H => H.elim (· hu) (· hd)
  refine ⟨He,?_⟩
  have H := transfer75 h hpmin hca He
  obtain ⟨h6,_,_⟩ := inputs75 h hca hu15
  obtain ⟨m,rfl⟩ := h6
  rw [show 2*(6*m)/3=4*m by omega] at H
  nlinarith only [H]

end Stage75
#print axioms Stage75.frontier75
#print axioms Stage75.upperSector75
