import SquareGap70
namespace Stage70
set_option maxHeartbeats 0

/-- Exact copied predicates from stages 68 and 69, in a fresh namespace;
    this makes the new elementary proof independently reproducible. -/
def chart68 (b u d : Nat) : Bool :=
  decide (3≤u ∧ u≤15 ∧ u%2=1 ∧ b*b+b*u≤d ∧ d<195+u*(b+1) ∧ d%2=1 ∧ d%3≠0)

def front68 (b : Nat) : List (Nat×Nat) :=
  ((List.range 16).flatMap (fun u => (List.range 390).map (fun d => (u,d)))).filter
    (fun z => chart68 b z.1 z.2)

def bennett68 (b : Nat) : List (Nat×Nat) :=
  (front68 b).filter (fun z => decide (z.1.Coprime z.2))

def intervals69 : List (Nat×Nat×Nat×Nat) :=
  [(6,3,149,167),
   (6,3,169,215),
   (6,5,167,179),
   (6,5,181,229),
   (6,7,185,187),
   (6,7,191,227),
   (6,7,229,241),
   (6,9,203,203),
   (6,9,205,227),
   (6,9,229,257),
   (6,11,221,235),
   (6,11,239,271),
   (6,13,239,253),
   (6,13,257,283),
   (6,15,257,271),
   (6,15,277,299),
   (12,3,181,233),
   (12,5,209,241),
   (12,5,247,259),
   (12,7,229,229),
   (12,7,239,257),
   (12,7,263,283),
   (12,9,269,283),
   (12,9,287,311),
   (12,11,299,305),
   (12,11,307,337),
   (12,13,329,331),
   (12,13,335,361),
   (12,15,361,367),
   (12,15,371,389)]

def matches69 (b u d : Nat) (r : Nat×Nat×Nat×Nat) : Bool :=
  decide (b=r.1 ∧ u=r.2.1 ∧ r.2.2.1≤d ∧ d≤r.2.2.2)
def killed69 (b u d : Nat) : Bool := intervals69.any (matches69 b u d)

def remaining69 (b : Nat) : List (Nat×Nat) :=
  (bennett68 b).filter (fun z => !killed69 b z.1 z.2)


def remaining70 : List (Nat×Nat) :=
  (remaining69 6).filter (fun z => decide (6*z.1+59≤z.2))

theorem frontier70 (p q a b c d t u : Nat)
    (hp : p.Prime) (hpmin : 970000000000000<p)
    (hheight : 2^a≤p) (hca : c<a) (htu : u≤t) (hu : 3≤u ∧ u≤15 ∧ Odd u)
    (hTo : Odd t) (hb : b=6∨b=12) (hprior : (u,d)∈remaining69 b)
    (hx : 2^a*p^b+1=3*q) (hy : 2^c*p^d+1=3^t*q^u) :
    b=6 ∧ (u,d)∈remaining70 := by
  have H := (List.mem_filter.mp hprior).1
  have H1 := (List.mem_filter.mp H).1
  have H2 := (List.mem_filter.mp H1).2
  have H3 := of_decide_eq_true H2
  change 3≤u ∧ u≤15 ∧ u%2=1 ∧ b*b+b*u≤d ∧ d<195+u*(b+1) ∧ d%2=1 ∧ d%3≠0 at H3
  obtain ⟨hb6,hD⟩ := excludeTwelve70 p q a b c d t u hp hpmin hheight hca htu hu hTo hb H3.2.2.2.1 H3.2.2.2.2.1 hx hy
  subst b
  exact ⟨rfl,List.mem_filter.mpr ⟨hprior,decide_eq_true hD⟩⟩

theorem counts70 : (remaining69 6).length=233 ∧ (remaining69 12).length=31 ∧ remaining70.length=188 := by native_decide
#print axioms Stage70.frontier70
#print axioms Stage70.counts70
end Stage70

