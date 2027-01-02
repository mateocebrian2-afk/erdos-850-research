import Mathlib.Tactic
namespace SymbolicRankSix850

def transfer2 (a u : Nat) : Nat :=
  (a%2+(a/2)*(u%2))%2 + 2*((a/2)*(u/2)%2)

def transfer3 (a u : Nat) : Nat :=
  (a%2+(a/4)*(u%2))%2 + 2*((a/2%2+(a/4)*(u/2%2))%2) +
    4*((a/4)*(u/4)%2)

theorem left_unique :
    ∀ u a b : Fin 4, transfer2 a.val u.val = 2 →
      transfer2 b.val u.val = 2 → a = b := by decide

theorem right_unique :
    ∀ u a b : Fin 4, transfer2 a.val u.val = 3 →
      transfer2 b.val u.val = 3 → a = b := by decide

theorem center_unique :
    ∀ u a b : Fin 8, transfer3 a.val u.val = 5 →
      transfer3 b.val u.val = 5 → a = b := by decide

theorem left_odd_signature :
    ∀ u a : Fin 4, transfer2 a.val u.val = 2 → u.val/2=1 := by decide

theorem center_odd_signature :
    ∀ u a : Fin 8, transfer3 a.val u.val = 5 → u.val/4=1 := by decide

theorem right_odd_signature :
    ∀ u a : Fin 4, transfer2 a.val u.val = 3 → u.val/2=1 := by decide

-- The parity atlas gives a single transformed pattern, even when the
-- actual generator signatures are not the reference signatures.
theorem equal_actual_parities (u w a a' c c' : Fin 4) (v b b' : Fin 8)
    (h1 : transfer2 a.val u.val=2) (h2 : transfer2 a'.val u.val=2)
    (h3 : transfer3 b.val v.val=5) (h4 : transfer3 b'.val v.val=5)
    (h5 : transfer2 c.val w.val=3) (h6 : transfer2 c'.val w.val=3) :
    a=a' ∧ b=b' ∧ c=c' :=
  ⟨left_unique u a a' h1 h2, center_unique v b b' h3 h4,
    right_unique w c c' h5 h6⟩

-- Bookkeeping for products: parity of the transformed exponent is
-- governed only by the two input parities.
theorem parity_transfer (a b k : Nat) :
    (a+b*k)%2 = (a%2+(b%2)*(k%2))%2 := by
  rw [Nat.add_mod, Nat.mul_mod]
  simp [Nat.add_mod, Nat.mul_mod]

-- External Størmer squareclass separation is an explicit hypothesis:
-- same support and all equal exponent parities imply equal centers.
theorem close_family (N M : Nat) (u w a a' c c' : Fin 4) (v b b' : Fin 8)
    (stormer : a=a' → b=b' → c=c' → N=M)
    (h1 : transfer2 a.val u.val=2) (h2 : transfer2 a'.val u.val=2)
    (h3 : transfer3 b.val v.val=5) (h4 : transfer3 b'.val v.val=5)
    (h5 : transfer2 c.val w.val=3) (h6 : transfer2 c'.val w.val=3) : N=M := by
  obtain ⟨ha,hb,hc⟩ := equal_actual_parities u w a a' c c' v b b' h1 h2 h3 h4 h5 h6
  exact stormer ha hb hc


-- Complete small-modulus endpoint cover. Closure of the displayed lists
-- under the two squared generators and the finite membership computation
-- are kernel checked, without native_decide.
def HLeft : List Nat := [1,4,16,64,139,256,394,406,469,529,556,901,1024,1231,1234,1576,1624,1699,1726,1876,1999,2116,2131,2224,3106,3199,3214,3331,3454,3604,3631,3706,3754,4096,4099,4306,4429,4774,4801,4861,4924,4936,5074,5191,5266,5314,5326,5329,5821,6031,6304,6421,6496,6529,6796,6829,6904,7021,7294,7504]
def HRight : List Nat := [1,4,16,64,256,394,406,1024,1231,1234,1576,1624,1999,3331,3706,3754,4096,4099,4306,4924,4936,5074,5266,5314,5326,5329,6304,6496,6829,7021]
def leftCenters : List (Nat × Nat) := [(5,0),(65,0),(140,0),(395,0),(470,0),(530,0),(1025,0),(1140,2),(1235,0),(1485,2),(1605,2),(1620,2),(1625,0),(1680,2),(1700,0),(1725,2),(1920,2),(2000,0),(2100,2),(2225,0),(2235,2),(2265,2),(2295,2),(2880,2),(2985,2),(3200,0),(3215,0),(3455,0),(3570,2),(3600,2),(3605,0),(3630,2),(3755,0),(3765,2),(3945,2),(4100,0),(4140,2),(4185,2),(4245,2),(4260,2),(4380,2),(4430,0),(4725,2),(4775,0),(4925,0),(5075,0),(5315,0),(5330,0),(6090,2),(6105,2),(6305,0),(6530,0),(6720,2),(6830,0),(6905,0),(7140,2),(7295,0),(7505,0),(7755,2),(7770,2)]
def rightCenters : List (Nat × Nat) := [(0,0),(15,0),(255,0),(405,0),(555,3),(900,3),(1230,0),(1575,0),(1725,3),(1875,3),(2115,3),(2130,3),(3105,3),(3330,0),(3630,3),(3705,0),(4095,0),(4305,0),(4800,3),(4860,3),(4935,0),(5190,3),(5265,0),(5325,0),(5820,3),(6030,3),(6420,3),(6495,0),(6795,3),(7020,0)]
def rep (p k : Nat) : Nat := (if k%2=1 then 2 else 1)*(if k/2=1 then p else 1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem left_even_closure :
    HLeft.contains 1 = true ∧
    HLeft.all (fun x => HLeft.contains (x*4%7995) &&
      HLeft.contains (x*(431*431)%7995)) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem right_even_closure :
    HRight.contains 1 = true ∧
    HRight.all (fun x => HRight.contains (x*4%7995) &&
      HRight.contains (x*(863*863)%7995)) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem left_cover :
    HLeft.all (fun x => (List.range 4).all (fun k =>
      let n := (x*rep 431 k+1)%7995
      if n%5=0 then leftCenters.contains (n,k) else true)) = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem right_cover :
    HRight.all (fun x => (List.range 4).all (fun k =>
      let n := (x*rep 863 k+7994)%7995
      if n%5=0 then rightCenters.contains (n,k) else true)) = true := by decide

def commonSmall : List (Nat × Nat × Nat) :=
  leftCenters.flatMap fun x => (rightCenters.filter fun y => y.1 == x.1).map fun y => (x.1,x.2,y.2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem common_small_exact : commonSmall = [(1725,2,3),(3630,2,3)] := by decide

-- Only endpoints are needed for Størmer separation. The center can have
-- arbitrary support and its parity is not constrained.
theorem close_endpoint_family (N M : Nat) (u w a a' c c' : Fin 4)
    (stormer : a=a' → c=c' → N=M)
    (h1 : transfer2 a.val u.val=2) (h2 : transfer2 a'.val u.val=2)
    (h5 : transfer2 c.val w.val=3) (h6 : transfer2 c'.val w.val=3) : N=M :=
  stormer (left_unique u a a' h1 h2) (right_unique w c c' h5 h6)

#print axioms left_even_closure
#print axioms right_even_closure
#print axioms left_cover
#print axioms right_cover
#print axioms common_small_exact
#print axioms close_endpoint_family

#print axioms left_unique
#print axioms right_unique
#print axioms center_unique
#print axioms left_odd_signature
#print axioms center_odd_signature
#print axioms right_odd_signature
#print axioms equal_actual_parities
#print axioms parity_transfer
#print axioms close_family
end SymbolicRankSix850
