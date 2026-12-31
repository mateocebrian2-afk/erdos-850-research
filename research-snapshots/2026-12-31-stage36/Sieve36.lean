import TMin34
namespace Cubic850.N36
open Nat
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

def factors185 : List ℕ := [2, 4, 10, 82, 88573, 6562, 44287, 3138105961, 12009401246141600401, 147786304447961536555443758330399392801]
theorem exclude185 {p : ℕ} (hp : p.Prime) (hpB : 100000000<p) :
    ¬ p^5 ∣ 3^176-1 := by
  intro h
  have hprod : factors185.prod = 3^176-1 := by native_decide
  rw [←hprod] at h
  obtain ⟨x,hx,hxD⟩ := N34.powMember hp hpB factors185 (by native_decide) (by native_decide) h
  simp only [factors185,List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD

def factors193 : List ℕ := [2, 4, 10, 82, 47071589413, 23535794707, 886293811965250109593, 1289, 743170846305411756447828504941347481129]
theorem exclude193 {p : ℕ} (hp : p.Prime) (hpB : 100000000<p) :
    ¬ p^5 ∣ 3^184-1 := by
  intro h
  have hprod : factors193.prod = 3^184-1 := by native_decide
  rw [←hprod] at h
  obtain ⟨x,hx,hxD⟩ := N34.powMember hp hpB factors193 (by native_decide) (by native_decide) h
  simp only [factors193,List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD

def factors209 : List ℕ := [2, 4, 10, 121, 82, 61, 5905, 3501192601, 42521761, 3472494301, 12157459571411559505, 147808829371954765053024672147659008801]
theorem exclude209 {p : ℕ} (hp : p.Prime) (hpB : 100000000<p) :
    ¬ p^5 ∣ 3^200-1 := by
  intro h
  have hprod : factors209.prod = 3^200-1 := by native_decide
  rw [←hprod] at h
  obtain ⟨x,hx,hxD⟩ := N34.powMember hp hpB factors209 (by native_decide) (by native_decide) h
  simp only [factors209,List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD

def factors217 : List ℕ := [2, 4, 10, 82, 797161, 6562, 398581, 254186582833, 78793681575935040230881, 1249, 13729, 475356961, 780464337846444296785447886881]
theorem exclude217 {p : ℕ} (hp : p.Prime) (hpB : 100000000<p) :
    ¬ p^5 ∣ 3^208-1 := by
  intro h
  have hprod : factors217.prod = 3^208-1 := by native_decide
  rw [←hprod] at h
  obtain ⟨x,hx,hxD⟩ := N34.powMember hp hpB factors217 (by native_decide) (by native_decide) h
  simp only [factors217,List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD

def factors233 : List ℕ := [2, 4, 10, 1093, 82, 547, 6562, 478297, 43046722, 278985273841, 79754287264151255290081, 14561, 45697, 101921, 643553, 378369377, 67765601, 5685756833]
theorem exclude233 {p : ℕ} (hp : p.Prime) (hpB : 100000000<p) :
    ¬ p^5 ∣ 3^224-1 := by
  intro h
  have hprod : factors233.prod = 3^224-1 := by native_decide
  rw [←hprod] at h
  obtain ⟨x,hx,hxD⟩ := N34.powMember hp hpB factors233 (by native_decide) (by native_decide) h
  simp only [factors233,List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD

def factors241 : List ℕ := [2, 4, 10, 82, 34315188682441, 17157594341221, 471012869724624483492160369, 233, 4177, 277991360381003661564752468378981135693842991081]
theorem exclude241 {p : ℕ} (hp : p.Prime) (hpB : 100000000<p) :
    ¬ p^5 ∣ 3^232-1 := by
  intro h
  have hprod : factors241.prod = 3^232-1 := by native_decide
  rw [←hprod] at h
  obtain ⟨x,hx,hxD⟩ := N34.powMember hp hpB factors241 (by native_decide) (by native_decide) h
  simp only [factors241,List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.orderNoFifth (Q:=277991360381003661564752468378981135693842991081) (F:=13555082607560) (g:=98061379759446078934477271731974250042534287088) [2, 2, 2, 5, 13, 23, 29, 59, 662401]
      (by decide) (by decide) (by decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) hp hxD

def factors257 : List ℕ := [2, 4, 10, 82, 308836698141973, 154418349070987, 38152042447694583162864989881, 81516726600079249, 21775844224805408923066692226998392022049]
theorem exclude257 {p : ℕ} (hp : p.Prime) (hpB : 100000000<p) :
    ¬ p^5 ∣ 3^248-1 := by
  intro h
  have hprod : factors257.prod = 3^248-1 := by native_decide
  rw [←hprod] at h
  obtain ⟨x,hx,hxD⟩ := N34.powMember hp hpB factors257 (by native_decide) (by native_decide) h
  simp only [factors257,List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.orderNoFifth (Q:=21775844224805408923066692226998392022049) (F:=977786494564336992) (g:=8816052912779827673436574482234406809187) [2, 2, 2, 2, 2, 3, 3, 31, 61, 2932411, 612259]
      (by decide) (by decide) (by decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) hp hxD

def factors265 : List ℕ := [2, 4, 10, 82, 6562, 43046722, 1853020188851842, 3433683820292512484657849089282, 2, 257, 275201, 138424618868737, 3913786281514524929, 153849834853910661121]
theorem exclude265 {p : ℕ} (hp : p.Prime) (hpB : 100000000<p) :
    ¬ p^5 ∣ 3^256-1 := by
  intro h
  have hprod : factors265.prod = 3^256-1 := by native_decide
  rw [←hprod] at h
  obtain ⟨x,hx,hxD⟩ := N34.powMember hp hpB factors265 (by native_decide) (by native_decide) h
  simp only [factors265,List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD

def factors281 : List ℕ := [2, 4, 10, 82, 6562, 64570081, 32285041, 1667718169966657, 3391809627362115990942509466241, 17, 5641553, 23229617, 2670091735108484737, 1981703105982814843334309489]
theorem exclude281 {p : ℕ} (hp : p.Prime) (hpB : 100000000<p) :
    ¬ p^5 ∣ 3^272-1 := by
  intro h
  have hprod : factors281.prod = 3^272-1 := by native_decide
  rw [←hprod] at h
  obtain ⟨x,hx,hxD⟩ := N34.powMember hp hpB factors281 (by native_decide) (by native_decide) h
  simp only [factors281,List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD

def factors289 : List ℕ := [2, 4, 10, 121, 1093, 82, 61, 547, 5905, 478297, 189150889201, 42521761, 278985273841, 374857981681, 88627861745706059693281, 281, 18481, 1240330717919417758486491085168656671801]
theorem exclude289 {p : ℕ} (hp : p.Prime) (hpB : 100000000<p) :
    ¬ p^5 ∣ 3^280-1 := by
  intro h
  have hprod : factors289.prod = 3^280-1 := by native_decide
  rw [←hprod] at h
  obtain ⟨x,hx,hxD⟩ := N34.powMember hp hpB factors289 (by native_decide) (by native_decide) h
  simp only [factors289,List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD

def factors305 : List ℕ := [2, 4, 10, 82, 225141952945498681, 112570976472749341, 20275559590445256970656133087295377, 410257, 9537896093307601, 4106523677041507922228794417, 31199592961514012689]
theorem exclude305 {p : ℕ} (hp : p.Prime) (hpB : 100000000<p) :
    ¬ p^5 ∣ 3^296-1 := by
  intro h
  have hprod : factors305.prod = 3^296-1 := by native_decide
  rw [←hprod] at h
  obtain ⟨x,hx,hxD⟩ := N34.powMember hp hpB factors305 (by native_decide) (by native_decide) h
  simp only [factors305,List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD

def factors313 : List ℕ := [2, 4, 10, 82, 6562, 581130733, 290565367, 135085171767299209, 22253662965122843016573804608007121, 507451442443788899165240329482668362950054541832902585238747279444641]
theorem exclude313 {p : ℕ} (hp : p.Prime) (hpB : 100000000<p) :
    ¬ p^5 ∣ 3^304-1 := by
  intro h
  have hprod : factors313.prod = 3^304-1 := by native_decide
  rw [←hprod] at h
  obtain ⟨x,hx,hxD⟩ := N34.powMember hp hpB factors313 (by native_decide) (by native_decide) h
  simp only [factors313,List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.noFifthSmall hpB (by decide) (by decide) hxD
  · exact N34.orderNoFifth (Q:=507451442443788899165240329482668362950054541832902585238747279444641) (F:=22525008769164692874523007468103840) (g:=278561967048622874888857597432543360690402432509265489721434514719437) [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 5, 7, 13, 19, 37, 41, 73, 97, 577, 757, 769, 6481, 530713]
      (by decide) (by decide) (by decide) (by native_decide) (by native_decide)
      (by native_decide) (by native_decide) hp hxD

theorem t_min329 {p q a b c d t : ℕ} (s : Baja23 p q a b c d t 9) : 329≤t := by
  obtain ⟨_,_,hcop,ha,_,_,_,hpdiv,hs,_,_,_,hdiv,_,_⟩ := s.basic
  have hp := s.umbral.1
  have hd := s.d5
  have h : 3^82 < 3^((t-9)/2) := calc
    3^82 < (2:ℕ)^130 := by decide
    _ = (2^26)^5 := by decide
    _ ≤ p^5 := Nat.pow_le_pow_left (by omega) _
    _ ≤ p^d := Nat.pow_le_pow_right (by omega) hd
    _ < _ := hs
  have H := (Nat.pow_lt_pow_iff_right (by decide : (1:ℕ)<3)).mp h
  have h8 : 8∣t-9 := (pow_dvd_pow 2 (show 3≤a-2 by omega)).trans hdiv
  have h3 : ¬3∣t := by
    intro h
    have H := Nat.dvd_gcd h (by decide : 3∣9)
    rw [hcop.gcd_eq_one] at H
    exact (by decide : ¬3∣1) H
  have hP : p^5∣3^(t-9)-1 := (pow_dvd_pow p s.d5).trans hpdiv
  by_contra! h
  have H' : t=185 ∨ t=193 ∨ t=209 ∨ t=217 ∨ t=233 ∨ t=241 ∨ t=257 ∨ t=265 ∨ t=281 ∨ t=289 ∨ t=305 ∨ t=313 := by
    obtain ⟨w,hw⟩ := h8
    have hwL : 21≤w := by omega
    have hwU : w≤39 := by omega
    interval_cases w <;> omega
  rcases H' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact exclude185 s.hp hp hP
  · exact exclude193 s.hp hp hP
  · exact exclude209 s.hp hp hP
  · exact exclude217 s.hp hp hP
  · exact exclude233 s.hp hp hP
  · exact exclude241 s.hp hp hP
  · exact exclude257 s.hp hp hP
  · exact exclude265 s.hp hp hP
  · exact exclude281 s.hp hp hP
  · exact exclude289 s.hp hp hP
  · exact exclude305 s.hp hp hP
  · exact exclude313 s.hp hp hP

end Cubic850.N36
#print axioms Cubic850.N36.t_min329
