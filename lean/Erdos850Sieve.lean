/-!
# The exact congruence sieve as a Lean program

This file contains only executable definitions (no Mathlib), so that it compiles quickly and can
be run on its own. `Erdos850Formal.SieveSound` proves that `checkSet S chain = true` excludes every
match whose set of changing primes is `S`.

A *placement* assigns each prime of `S` to one offset, or `2` to both endpoints. A *path* is a
choice, for each period of the chain, of exponent digits modulo that period, each lifting the
previous one. `go` returns `true` if some path passes every test at every period; `checkSet`
returns `true` when no placement has such a path.
-/

namespace Erdos850.Sieve

/-- `b ^ e % m` by repeated squaring. -/
def powMod (b e m : Nat) : Nat :=
  if h : e = 0 then 1 % m
  else
    let r := powMod b (e / 2) m
    let r2 := r * r % m
    if e % 2 = 0 then r2 else r2 * (b % m) % m
termination_by e
decreasing_by omega

/-- `(∏ bs[h] ^ ds[h]) % m`. -/
def ppm : List Nat → List Nat → Nat → Nat
  | b :: bs, d :: ds, m => powMod b d m * ppm bs ds m % m
  | _, _, m => 1 % m

/-- Trial division by `d, d + 1, …` while `d * d ≤ n`. -/
def trialDiv (n : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | d, fuel + 1 => n < d * d || (n % d != 0 && trialDiv n (d + 1) fuel)

/-- Primality by trial division. -/
def isPrimeB (n : Nat) : Bool := 2 ≤ n && trialDiv n 2 n

/-! ### Discrete-logarithm tables

For each prime `p < 5000` the program builds `pw[k] = g ^ k % p` (`k < p - 1`) and `lg[a]` with
`pw[lg[a]] = a` (`0 < a < p`), then checks both identities. A product of powers of bases prime to
`p` is then `pw[(∑ digit · lg[base]) % (p - 1)]`. Tables that fail the check are not used. -/

structure LogTab where
  g : Nat
  lg : Array Nat
  pw : Array Nat
  deriving Inhabited

/-- Powers of `g` modulo `p`, `g ^ 0, …, g ^ (p - 2)`. -/
def powTable (g p : Nat) : Array Nat :=
  ((List.range (p - 1)).foldl (fun (acc : Array Nat × Nat) _ => (acc.1.push acc.2, acc.2 * g % p))
    (#[], 1 % p)).1

/-- First `g ≥ 2` whose powers reach every nonzero residue (no proof needed: the table is checked). -/
def findGen (p : Nat) : Nat :=
  ((List.range p).find? fun g => 2 ≤ g &&
    (((powTable g p).toList.drop 1).all fun v => v != 1)).getD 2

def mkTab (p : Nat) : LogTab :=
  let g := findGen p
  let pw := powTable g p
  let lg := (List.range (p - 1)).foldl (fun (acc : Array Nat) k => acc.set! (pw[k]!) k)
    (Array.replicate p 0)
  ⟨g, lg, pw⟩

/-- The checks that make a table usable. -/
def tabOK (p : Nat) (t : LogTab) : Bool :=
  t.pw.size == p - 1 && t.lg.size == p && t.g % p != 0 &&
  (List.range (p - 1)).all (fun k => t.pw[k]! == powMod t.g k p) &&
  (List.range p).all (fun a => a == 0 || (t.lg[a]! < p - 1 && t.pw[t.lg[a]!]! == a))

def mkTabChecked (p : Nat) : Option LogTab :=
  if 3 ≤ p && isPrimeB p then
    let t := mkTab p
    if tabOK p t then some t else none
  else none

/-- Checked tables for the numbers below `n`. -/
def tabsOf (n : Nat) : Array (Option LogTab) := (Array.range n).map mkTabChecked

/-- Checked tables for the primes below 5000 (computed once). -/
def tabs : Array (Option LogTab) := tabsOf 5000

def logSum (t : LogTab) (p : Nat) : List Nat → List Nat → Nat
  | b :: bs, d :: ds => d * t.lg[b % p]! + logSum t p bs ds
  | _, _ => 0

/-- `ppm` through the tables `T` when possible. -/
def ppmLWith (T : Array (Option LogTab)) (bs ds : List Nat) (p : Nat) : Nat :=
  match T[p]? with
  | some (some t) =>
    if bs.all (· % p != 0) then t.pw[logSum t p bs ds % (p - 1)]! else ppm bs ds p
  | _ => ppm bs ds p

/-- `ppm` through the tables when possible. Always equal to `ppm` (`ppmL_eq`). -/
def ppmL (bs ds : List Nat) (p : Nat) : Nat := ppmLWith tabs bs ds p

/-- A level of the chain: its period, the previous period, the outside primes tested here and the
changing odd primes whose square is tested here. -/
structure Level where
  m : Nat
  step : Nat
  aux : List Nat
  shared : List Nat
  deriving Repr

/-- A function on the three offsets. -/
def tri {α : Type} (a b c : α) : Fin 3 → α
  | 0 => a
  | 1 => b
  | 2 => c

/-- The three lists of primes of a placement. -/
structure Placement where
  b : Fin 3 → List Nat

/-- Pinned-prime data of a placement: for each offset, the pinned primes (empty unless the offset
carries a single prime). -/
abbrev Pins := Fin 3 → List Nat

/-- A candidate digit vector at one offset, with the residues the joint tests need. -/
structure Cand where
  ds : List Nat
  sq : Bool
  auxv : List Nat
  shv : List Nat
  pin0 : List Bool
  pin1 : List Bool
  pin2 : List Bool

/-- All digit vectors lifting `prev` from period `step` to period `step * q`. -/
def lifts (step q : Nat) : List Nat → List (List Nat)
  | [] => [[]]
  | d :: ds => (List.range q).flatMap fun k => (lifts step q ds).map fun r => (d + step * k) :: r

/-- `s ^ ((p - 1) / gcd (p - 1) m) ≡ 1 (mod p)`: the test at a changing odd prime `p` outside the
offset, and the power-residue flag at a pinned prime. -/
def powRes (bs ds : List Nat) (m p : Nat) : Bool :=
  powMod (ppmL bs ds p) ((p - 1) / Nat.gcd (p - 1) m) p == 1 % p

/-- The unary tests of offset `j` at period `m`. -/
def unaryOK (S : List Nat) (pl : Placement) (m : Nat) (j : Fin 3) (ds : List Nat) : Bool :=
  (S.all fun p => p == 2 || (pl.b j).contains p || powRes (pl.b j) ds m p) &&
  (if j = 1 && S.contains 2 && !(pl.b 1).contains 2 then
      ppm (pl.b 1) ds 4 == (if (pl.b 0).contains 2 && (pl.b 2).contains 2 then 3 else 1)
   else true)

/-- Build the candidates of offset `j` at a level. -/
def cands (S : List Nat) (pl : Placement) (pins : Pins) (lv : Level) (j : Fin 3)
    (prev : List Nat) : List Cand :=
  ((lifts lv.step (lv.m / lv.step) prev).filter (unaryOK S pl lv.m j)).map fun ds =>
    { ds := ds
      sq := ds.all (· % 2 == 0)
      auxv := lv.aux.map (ppmL (pl.b j) ds)
      shv := lv.shared.map fun p => ppm (pl.b j) ds (p * p)
      pin0 := if j = 0 then [] else (pins 0).map (powRes (pl.b j) ds lv.m)
      pin1 := if j = 1 then [] else (pins 1).map (powRes (pl.b j) ds lv.m)
      pin2 := if j = 2 then [] else (pins 2).map (powRes (pl.b j) ds lv.m) }

/-- The test at an outside prime `q` with `q - 1 ∣ m`, on the residues `u, v, w` of the three
offsets: no two equal unless both are `1`, and the progression identity. -/
def auxOK (q u v w : Nat) : Bool :=
  (u != v || u == 1) && (u != w || u == 1) && (v != w || v == 1) &&
  ((2 * u * w + 2 * v) % q == (u * v + w * v + u + w) % q)

/-- The test modulo `p ^ 2` at a changing odd prime `p` with `p (p - 1) ∣ m`, owned by offset `i`. -/
def sharedOK (p : Nat) (i : Fin 3) (u v w : Nat) : Bool :=
  let q := p * p
  match i with
  | 0 => (v + 1) % q == (2 * w) % q
  | 1 => (u + w) % q == 2 % q
  | 2 => (2 * u) % q == (v + 1) % q

/-- The offset that owns `p` (the first offset whose list contains it). -/
def owner (pl : Placement) (p : Nat) : Fin 3 :=
  if (pl.b 0).contains p then 0 else if (pl.b 1).contains p then 1 else 2

/-- All joint tests on a triple of candidates. -/
def jointOK (pl : Placement) (pins : Pins) (lv : Level) (a b c : Cand) : Bool :=
  !((a.sq && b.sq) || (a.sq && c.sq) || (b.sq && c.sq)) &&
  ((lv.aux.zip ((a.auxv.zip b.auxv).zip c.auxv)).all fun (q, (u, v), w) => auxOK q u v w) &&
  ((lv.shared.zip ((a.shv.zip b.shv).zip c.shv)).all fun (p, (u, v), w) =>
      sharedOK p (owner pl p) u v w) &&
  ((pins 0).isEmpty || (b.pin0.zip c.pin0).all fun (s, t) => s || t) &&
  ((pins 1).isEmpty || (a.pin1.zip c.pin1).all fun (s, t) => s || t) &&
  ((pins 2).isEmpty || (a.pin2.zip b.pin2).all fun (s, t) => s || t)

/-- Centre candidates worth trying for endpoint residues `u, w` at the first outside prime `q`: the
identity fixes the centre residue unless `u = w = 1`. -/
def centre (q u w : Nat) : Option Nat :=
  if u == 1 && w == 1 then none
  else
    let den := (2 * q + 2 - u - w) % q
    let num := (u + w + 2 * q - 2 * (u * w % q)) % q
    some (if den == 0 then q else num * powMod den (q - 2) q % q)

/-- Index the centre candidates by their residue at the first outside prime. -/
def buckets (q : Nat) (T : List Cand) : Array (List Cand) :=
  T.foldl (fun acc c => acc.modify (c.auxv.headD 0) (c :: ·)) (Array.replicate q [])

/-- Is there a triple passing the joint tests whose continuation succeeds? -/
def joinAny (pl : Placement) (pins : Pins) (lv : Level) (T0 T1 T2 : List Cand)
    (k : Cand → Cand → Cand → Bool) : Bool :=
  match lv.aux with
  | [] => T0.any fun a => T1.any fun b => T2.any fun c => jointOK pl pins lv a b c && k a b c
  | q :: _ =>
    let B := buckets q T1
    T0.any fun a => T2.any fun c =>
      let mids := match centre q (a.auxv.headD 0) (c.auxv.headD 0) with
        | none => T1
        | some v => B.getD v []
      mids.any fun b => jointOK pl pins lv a b c && k a b c

/-- `true` if some path survives every level. -/
def go (S : List Nat) (pl : Placement) (pins : Pins) : List Level → (Fin 3 → List Nat) → Bool
  | [], _ => true
  | lv :: rest, prev =>
    joinAny pl pins lv (cands S pl pins lv 0 (prev 0)) (cands S pl pins lv 1 (prev 1))
      (cands S pl pins lv 2 (prev 2))
      (fun a b c => go S pl pins rest (tri a.ds b.ds c.ds))

/-- Codes of placements: one code per prime, `0, 1, 2` for one offset, `3` (only for `2`) for both
endpoints. -/
def codes : List Nat → List (List Nat)
  | [] => [[]]
  | p :: ps => (List.range (if p = 2 then 4 else 3)).flatMap fun t => (codes ps).map (t :: ·)

/-- Does code `t` put a prime at offset `j`? -/
def onOffset (t : Nat) (j : Fin 3) : Bool := t == j.val || (t == 3 && j.val != 1)

/-- The primes at each offset (computed once; `tri` stores the three lists). -/
def placementOf (S cs : List Nat) : Placement :=
  let g := fun j : Fin 3 => ((S.zip cs).filter fun (_, t) => onOffset t j).map Prod.fst
  ⟨tri (g 0) (g 1) (g 2)⟩

/-- Multiplicative order of `p` modulo `q` (search up to `q`). -/
def ordMod (p q : Nat) : Nat :=
  ((List.range q).find? fun k => 0 < k && powMod p k q == 1).getD 0

/-- Is `o` the multiplicative order of `p` modulo `q`? (`p ^ o ≡ 1`, and `p ^ (o / r) ≢ 1` for every
divisor `r > 1` of `o`.) -/
def isOrd (p q o : Nat) : Bool :=
  0 < o && powMod p o q == 1 &&
  (List.range (o + 1)).all fun r => r ≤ 1 || o % r != 0 || powMod p (o / r) q != 1

/-- One step of `pinL`: multiply in the order of `p` modulo `q`, or give up with `0`. -/
def pinStep (p L q : Nat) : Nat :=
  if L != 0 && isOrd p q (ordMod p q) then Nat.lcm L (ordMod p q) else 0

/-- `lcm` of the orders of `p` modulo the odd primes of `S` other than `p`, or `0` if some order
fails its check. -/
def pinL (S : List Nat) (p : Nat) : Nat :=
  (S.filter fun q => q != 2 && q != p).foldl (pinStep p) 1

/-- Pinned primes for a pure offset carrying `p`: the primes `ℓ` of `cands` (odd, outside `S`)
with `p ^ L ≡ 1 (mod ℓ)`, at most `cap` of them. -/
def pinList (S : List Nat) (cands : List Nat) (p cap : Nat) : List Nat :=
  let L := pinL S p
  if L == 0 then [] else (cands.filter fun l => powMod p L l == 1).take cap

/-- Pinned primes for every prime of `S` (used when an offset carries that prime alone). -/
def pinTable (S : List Nat) : List (Nat × List Nat) :=
  let cands := (List.range 5000).filter fun l => 3 ≤ l && !S.contains l && isPrimeB l
  S.map fun p => (p, pinList S cands p 64)

/-- The pinned primes of one offset. -/
def pinsAt (tab : List (Nat × List Nat)) (pl : Placement) (usePins : Bool) (j : Fin 3) : List Nat :=
  match usePins, pl.b j with
  | true, [p] => ((tab.find? (·.1 == p)).map Prod.snd).getD []
  | _, _ => []

/-- The pinned primes of all offsets (computed once). -/
def pinsOf (tab : List (Nat × List Nat)) (pl : Placement) (usePins : Bool) : Pins :=
  tri (pinsAt tab pl usePins 0) (pinsAt tab pl usePins 1) (pinsAt tab pl usePins 2)

/-- The levels for the chain of successive factors `ks`, starting after period `step`, with outside
primes up to `auxMax`. -/
def buildLevels (S : List Nat) (auxMax : Nat) : List Nat → Nat → List Level
  | [], _ => []
  | k :: ks, step =>
    let m := step * k
    let aux := (List.range (auxMax + 1)).filter fun l =>
      3 ≤ l && isPrimeB l && !S.contains l && m % (l - 1) == 0 && step % (l - 1) != 0
    let shared := S.filter fun p =>
      p != 2 && m % (p * (p - 1)) == 0 && step % (p * (p - 1)) != 0
    ⟨m, step, aux, shared⟩ :: buildLevels S auxMax ks m

/-- The levels for the chain of successive factors `ks`. -/
def levelsOf (S : List Nat) (auxMax : Nat) (ks : List Nat) : List Level := buildLevels S auxMax ks 1

/-- No repeated element. -/
def nodupB : List Nat → Bool
  | [] => true
  | a :: l => !l.contains a && nodupB l

/-- `true` when every placement of `S` dies somewhere along the chain. -/
def checkSet (S : List Nat) (ks : List Nat) (usePins : Bool) : Bool :=
  let lvs := levelsOf S 1441 ks
  let tab := if usePins then pinTable S else []
  nodupB S && ks.head? == some 2 && ks.all (0 < ·) &&
  (codes S).all fun cs =>
    let pl := placementOf S cs
    (pl.b 0).isEmpty || (pl.b 1).isEmpty || (pl.b 2).isEmpty ||
      !go S pl (pinsOf tab pl usePins) lvs (fun j => (pl.b j).map fun _ => 0)

/-- Number of surviving placements (for diagnostics). -/
def survivors (S : List Nat) (ks : List Nat) (usePins : Bool) : Nat :=
  let lvs := levelsOf S 1441 ks
  let tab := if usePins then pinTable S else []
  ((codes S).filter fun cs =>
    let pl := placementOf S cs
    !((pl.b 0).isEmpty || (pl.b 1).isEmpty || (pl.b 2).isEmpty) &&
      go S pl (pinsOf tab pl usePins) lvs (fun j => (pl.b j).map fun _ => 0)).length

end Erdos850.Sieve
