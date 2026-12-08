/- A source-shaped evaluator for the fixed upstream tagged script generator.
The independent label/depth computation follows the pinned implementation-app
qsb2/p2wsh_tags.py events/script_of pipeline at upstream commit
3580b122962cca4089b92ae11cbd0ab1791682c5. Only the AllBlCllllf / 422,
gates-enabled branch is modeled; natural numeric literals suffice on this path.
This is a formal subset model;
Python extraction, interpreter behavior, and external source identity remain
separate from the kernel-checked refinement in Generator.Refinement. -/
module
public import PQSBImprove.Selection.PoolIsolation

@[expose] public section
namespace PQSBImprove.Generator.Source
open Selection

inductive Join
  | pair
  | alternating
  deriving DecidableEq, Repr

def Join.arity : Join → Nat
  | .pair => 2
  | .alternating => 3

def Join.bytes : Join → Bytes
  | .pair => [0x6e, 0x94, 0x90]
  | .alternating => [0x6f, 0x94, 0x94]

def schedule : List Char := "AllBlCllllf".toList
def joins : List Join := [.alternating, .pair, .pair]

structure Copy where
  group : Nat
  index : Nat
  deriving DecidableEq, Repr

inductive Event
  | tag (group above : Nat)
  | lookup (group copy above position : Nat)
  | free (above position : Nat)
  deriving DecidableEq, Repr

structure Planning where
  /-- Top first, reversing the upstream append/pop representation. -/
  copies : List Copy := []
  events : List Event := []
  positions : List (Copy × Nat) := []
  nextPosition : Nat := 0
  deriving DecidableEq, Repr

def groupOf : Char → Option Nat
  | 'A' => some 0
  | 'B' => some 1
  | 'C' => some 2
  | _ => none

def planningStep (state : Planning) (symbol : Char) : Option Planning :=
  match groupOf symbol with
  | some group => do
      let join ← joins[group]?
      let fresh := (List.range join.arity).map fun i => Copy.mk group i
      let stack := fresh.reverse ++ state.copies
      return { state with copies := stack, events := state.events ++ [.tag group stack.length] }
  | none =>
      if symbol = 'l' then
        match state.copies with
        | [] => none
        | copy :: rest => some {
            copies := rest
            events := state.events ++ [.lookup copy.group copy.index rest.length state.nextPosition]
            positions := state.positions ++ [(copy, state.nextPosition)]
            nextPosition := state.nextPosition + 1 }
      else if symbol = 'f' then some { state with
        events := state.events ++ [.free state.copies.length state.nextPosition]
        nextPosition := state.nextPosition + 1 }
      else none

def scan : List Char → Planning → Option Planning
  | [], state => if state.copies = [] then some state else none
  | symbol :: rest, state => (planningStep state symbol).bind (scan rest)

def plan : Option Planning := scan schedule {}

def groupPositions (planning : Planning) (group : Nat) : Option (List Nat) := do
  let join ← joins[group]?
  (List.range join.arity).mapM fun index =>
    (planning.positions.find? fun pair => pair.1 == Copy.mk group index).map Prod.snd

inductive Label
  | tag (group : Nat)
  | short (position : Nat)
  | keyA (position : Nat)
  | opening (position : Nat)
  | keyB (position : Nat)
  | index (position : Nat)
  deriving DecidableEq, Repr

/-- Bottom-first labels omit the ordinary signature, which is never fetched. -/
def witnessLabels (positions : Nat) : List Label :=
  (List.range joins.length).map Label.tag ++
    (List.range positions).reverse.flatMap fun i =>
      [.short i, .keyA i, .opening i, .keyB i, .index i]

inductive Atom
  | bytes (value : Bytes)
  | number (value : Nat)
  deriving DecidableEq, Repr

structure Emission where
  below : List Label
  pool : Int
  above : Int
  atoms : List Atom := []
  deriving DecidableEq, Repr

/-- Indexing failure and negative depths are explicit rather than silently
converted to a default index or a truncated natural number. -/
def depth (state : Emission) (label : Label) : Option Nat :=
  if label ∈ state.below then
    let result := state.above + state.pool + state.below.length - 1 - state.below.idxOf label
    if 0 ≤ result then some result.toNat else none
  else none

def fetchIndex (state : Emission) (position : Nat) : Option Emission := do
  let positionDepth ← depth state (.index position)
  return { state with
    below := state.below.erase (.index position)
    above := state.above + 1
    atoms := state.atoms ++ [.number positionDepth, .bytes [0x7a]] }

def fetchIndices : List Nat → Emission → Option Emission
  | [], state => some state
  | position :: rest, state => (fetchIndex state position).bind (fetchIndices rest)

def emitEvent (planning : Planning) (event : Event) (state : Emission) : Option Emission := do
  match event with
  | .tag group _ =>
      let positions ← groupPositions planning group
      let fetched ← fetchIndices positions state
      let join ← joins[group]?
      let selected := { fetched with
        pool := fetched.pool - 1
        above := fetched.above + 1
        atoms := fetched.atoms ++ [.bytes join.bytes, .bytes [0x7a]] }
      let positionDepth ← depth selected (.tag group)
      return { selected with
        below := selected.below.erase (.tag group)
        above := selected.above - 1
        atoms := selected.atoms ++ [.number positionDepth, .bytes [0x7a, 0xa6, 0x88]] }
  | .lookup _ _ _ position | .free _ position =>
      let fetched ← match event with
        | .free _ _ => fetchIndex state position
        | _ => some state
      let selected := { fetched with
        pool := fetched.pool - 1
        atoms := fetched.atoms ++ [.bytes [0x7a]] }
      let positionDepth ← depth selected (.opening position)
      return { selected with
        above := selected.above - 1
        atoms := selected.atoms ++ [.number positionDepth, .bytes [0x79, 0xa9, 0x88]] }

def emitEvents (planning : Planning) : List Event → Emission → Option Emission
  | [], state => some state
  | event :: rest, state => (emitEvent planning event state).bind (emitEvents planning rest)

def compile (commitments positions : Nat) : Option Emission := do
  let planning ← plan
  if planning.nextPosition ≠ positions then none else
    emitEvents planning planning.events ⟨witnessLabels positions, commitments, 0, []⟩

/-- The source encoder's magnitude loop, before its final sign-bit adjustment. -/
def magnitudeBytes : Nat → Nat → Bytes
  | 0, _ => []
  | fuel + 1, value =>
      if value = 0 then [] else UInt8.ofNat value :: magnitudeBytes fuel (value / 256)

def encodeNumber (value : Nat) : Bytes :=
  let payload := magnitudeBytes (value + 1) value
  match payload.reverse with
  | [] => []
  | last :: _ => if 128 ≤ last.toNat then payload ++ [0] else payload

/-- Direct pushes and the two longer source-supported encodings. The fixed
construction uses only the direct branch, but oversized data still fails. -/
def push (bytes : Bytes) : Option Bytes :=
  if bytes.length ≤ 75 then some (UInt8.ofNat bytes.length :: bytes)
  else if bytes.length ≤ 255 then some ([0x4c, UInt8.ofNat bytes.length] ++ bytes)
  else if bytes.length ≤ 520 then
    some ([0x4d, UInt8.ofNat bytes.length, UInt8.ofNat (bytes.length / 256)] ++ bytes)
  else none

def number (value : Nat) : Option Bytes :=
  if value = 0 then some [0]
  else if value ≤ 16 then some [UInt8.ofNat (80 + value)]
  else push (encodeNumber value)

def renderAtom : Atom → Option Bytes
  | .bytes bytes => some bytes
  | .number value => number value

def render : List Atom → Option Bytes
  | [] => some []
  | atom :: rest => do
      let head ← renderAtom atom
      let tail ← render rest
      return head ++ tail

def selection (commitments positions : Nat) : Option Bytes := do
  let state ← compile commitments positions
  if state.above ≠ 0 ∨ state.pool < 0 then none else
    let bytes ← render state.atoms
    return bytes ++ List.replicate (state.pool.toNat / 2) 0x6d ++
      List.replicate (state.pool.toNat % 2) 0x75

def gate (limit : Nat) : Option Bytes := render
  [.bytes [0x78], .number 3, .bytes [0x79, 0xad], .number 3, .bytes [0x79, 0x82],
   .number limit, .bytes [0x88, 0x78, 0xad, 0xab, 0xad, 0xad]]

def gateList : List Nat → Option Bytes
  | [] => some []
  | limit :: rest => do
      let head ← gate limit
      let tail ← gateList rest
      return head ++ tail

def load : List Bytes → Option Bytes
  | [] => some []
  | item :: rest => do
      let head ← push item
      let tail ← load rest
      return head ++ tail

/-- The fixed schedule's source-shaped generator. It independently computes
the selected numeric depths before rendering arbitrary commitment payloads. -/
def script (commitments : List Bytes) (pub : Bytes) (lengths : List Nat) : Option Bytes := do
  let initial ← load commitments.reverse
  let selectors ← selection commitments.length lengths.length
  let checks ← gateList lengths
  let final ← push pub
  return initial ++ selectors ++ checks ++ final ++ [0xac]

end PQSBImprove.Generator.Source
