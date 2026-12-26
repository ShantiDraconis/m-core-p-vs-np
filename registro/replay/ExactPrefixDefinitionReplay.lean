import MCore.Real.PNPNTMPathFrontier
import MCore.Real.CanonicalPSubsetNP
import MCore.Real.CanonicalCircuitBits
/- Isolated exact-definition replay. Do not import alongside original full modules
   with the same declaration names. Definitions copied unchanged from the historical pin.
   No assertion of tableau correctness is needed for the prefix counterexample. -/
namespace MCore
namespace Real
namespace PNPNTMTableauEncoding

open CircuitK1
open CanonicalFinalProof
open CanonicalCircuitBits
open PNPNTMPathFrontier

structure NTMLiteral where
  var : Nat
  positive : Bool
  deriving DecidableEq, Repr

abbrev NTMClause := List NTMLiteral

abbrev NTMCNF := List NTMClause

def ntmPos (v : Nat) : NTMLiteral := { var := v, positive := true }

def ntmNeg (v : Nat) : NTMLiteral := { var := v, positive := false }

def ntmLiteralCircuit (l : NTMLiteral) : Circuit :=
  if l.positive then .input l.var else .not (.input l.var)

def ntmClauseCircuit : NTMClause -> Circuit
  | [] => .const false
  | l :: ls => .or (ntmLiteralCircuit l) (ntmClauseCircuit ls)

def ntmCNFCircuit : NTMCNF -> Circuit
  | [] => .const true
  | c :: cs => .and (ntmClauseCircuit c) (ntmCNFCircuit cs)

def evalNTMLiteral (sigma : Assignment) (l : NTMLiteral) : Bool :=
  if l.positive then sigma l.var else !(sigma l.var)

def evalNTMClause (sigma : Assignment) : NTMClause -> Bool
  | [] => false
  | l :: ls => Bool.or (evalNTMLiteral sigma l) (evalNTMClause sigma ls)

def evalNTMCNF (sigma : Assignment) : NTMCNF -> Bool
  | [] => true
  | c :: cs => Bool.and (evalNTMClause sigma c) (evalNTMCNF sigma cs)

def ntmAlphabet : List (Option Bool) :=
  [none, some false, some true]

def ntmSymbolCode : Option Bool -> Nat
  | none => 0
  | some false => 1
  | some true => 2

def ntmRadius (x : BitString) (t : Nat) : Nat :=
  x.length + t + 1

def ntmStateCount (M : PolyNTMCandidate) : Nat :=
  M.stateCount + 1

def ntmStateSlots (M : PolyNTMCandidate) (t : Nat) : Nat :=
  (t + 1) * ntmStateCount M

def ntmHeadBase (M : PolyNTMCandidate) (t : Nat) : Nat :=
  ntmStateSlots M t

def ntmLeftBase (M : PolyNTMCandidate) (x : BitString) (t : Nat) : Nat :=
  ntmHeadBase M t + (t + 1) * 3

def ntmRightBase (M : PolyNTMCandidate) (x : BitString) (t : Nat) : Nat :=
  ntmLeftBase M x t + (t + 1) * ntmRadius x t * 3

def ntmChoiceBase (M : PolyNTMCandidate) (x : BitString) (t : Nat) : Nat :=
  ntmRightBase M x t + (t + 1) * ntmRadius x t * 3

def ntmStateVar
    (M : PolyNTMCandidate) (t s : Nat)
    (q : Fin (M.stateCount + 1)) : Nat :=
  s * ntmStateCount M + q.val

def ntmHeadVar
    (M : PolyNTMCandidate) (t s : Nat)
    (a : Option Bool) : Nat :=
  ntmHeadBase M t + s * 3 + ntmSymbolCode a

def ntmLeftVar
    (M : PolyNTMCandidate) (x : BitString) (t s i : Nat)
    (a : Option Bool) : Nat :=
  ntmLeftBase M x t +
    (s * ntmRadius x t + i) * 3 + ntmSymbolCode a

def ntmRightVar
    (M : PolyNTMCandidate) (x : BitString) (t s i : Nat)
    (a : Option Bool) : Nat :=
  ntmRightBase M x t +
    (s * ntmRadius x t + i) * 3 + ntmSymbolCode a

def ntmBranchBound (M : PolyNTMCandidate) : Nat :=
  (((List.ofFn fun q : Fin (M.stateCount + 1) => q).flatMap fun q =>
      ntmAlphabet.map fun a => (M.machine.transition q a).length)).foldl Nat.max 0

def ntmChoiceVar
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat)
    (q : Fin (M.stateCount + 1))
    (a : Option Bool) (j : Nat) : Nat :=
  ntmChoiceBase M x t +
    ((((s * ntmStateCount M + q.val) * 3 + ntmSymbolCode a) *
      (ntmBranchBound M + 1)) + j)

def ntmLitFor (v : Nat) (value : Bool) : NTMLiteral :=
  if value then ntmPos v else ntmNeg v

def ntmSetStateClauses
    (guard : NTMClause)
    (M : PolyNTMCandidate)
    (t s : Nat)
    (target : Fin (M.stateCount + 1)) : NTMCNF :=
  List.ofFn fun q : Fin (M.stateCount + 1) =>
    guard ++ [ntmLitFor (ntmStateVar M t s q) (decide (q = target))]

def ntmSetSymbolClauses
    (guard : NTMClause)
    (varAt : Option Bool -> Nat)
    (target : Option Bool) : NTMCNF :=
  ntmAlphabet.map fun a =>
    guard ++ [ntmLitFor (varAt a) (decide (a = target))]

def ntmCopySymbolClauses
    (guard : NTMClause)
    (oldVar newVar : Option Bool -> Nat) : NTMCNF :=
  ntmAlphabet.flatMap fun a =>
    [ guard ++ [ntmNeg (oldVar a), ntmPos (newVar a)]
    , guard ++ [ntmPos (oldVar a), ntmNeg (newVar a)] ]

def ntmCopyLeftAll
    (guard : NTMClause)
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat) : NTMCNF :=
  (List.range (ntmRadius x t)).flatMap fun i =>
    ntmCopySymbolClauses guard
      (ntmLeftVar M x t s i)
      (ntmLeftVar M x t (s + 1) i)

def ntmCopyRightAll
    (guard : NTMClause)
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat) : NTMCNF :=
  (List.range (ntmRadius x t)).flatMap fun i =>
    ntmCopySymbolClauses guard
      (ntmRightVar M x t s i)
      (ntmRightVar M x t (s + 1) i)

def ntmSetLeftCell
    (guard : NTMClause)
    (M : PolyNTMCandidate) (x : BitString) (t s i : Nat)
    (target : Option Bool) : NTMCNF :=
  ntmSetSymbolClauses guard (ntmLeftVar M x t s i) target

def ntmSetRightCell
    (guard : NTMClause)
    (M : PolyNTMCandidate) (x : BitString) (t s i : Nat)
    (target : Option Bool) : NTMCNF :=
  ntmSetSymbolClauses guard (ntmRightVar M x t s i) target

def ntmCopyLeftCell
    (guard : NTMClause)
    (M : PolyNTMCandidate) (x : BitString) (t : Nat)
    (oldS oldI newS newI : Nat) : NTMCNF :=
  ntmCopySymbolClauses guard
    (ntmLeftVar M x t oldS oldI)
    (ntmLeftVar M x t newS newI)

def ntmCopyRightCell
    (guard : NTMClause)
    (M : PolyNTMCandidate) (x : BitString) (t : Nat)
    (oldS oldI newS newI : Nat) : NTMCNF :=
  ntmCopySymbolClauses guard
    (ntmRightVar M x t oldS oldI)
    (ntmRightVar M x t newS newI)

def ntmCopyHeadCell
    (guard : NTMClause)
    (M : PolyNTMCandidate) (t oldS newS : Nat) : NTMCNF :=
  ntmCopySymbolClauses guard
    (ntmHeadVar M t oldS)
    (ntmHeadVar M t newS)

def ntmInitialCNF
    (M : PolyNTMCandidate) (x : BitString) (t : Nat) : NTMCNF :=
  let tape := inputTape x
  ntmSetStateClauses [] M t 0 M.machine.initial ++
  ntmSetSymbolClauses [] (ntmHeadVar M t 0) tape.head ++
  (List.range (ntmRadius x t)).flatMap (fun i =>
    ntmSetLeftCell [] M x t 0 i
      (tape.left.getD i M.machine.blank)) ++
  (List.range (ntmRadius x t)).flatMap (fun i =>
    ntmSetRightCell [] M x t 0 i
      (tape.right.getD i M.machine.blank))

def ntmIndexedTransitionsAux
    {State Symbol : Type} :
    Nat -> List (State × Symbol × Direction) ->
      List (Nat × (State × Symbol × Direction))
  | _, [] => []
  | j, tr :: rest => (j, tr) :: ntmIndexedTransitionsAux (j + 1) rest

def ntmIndexedTransitions
    {State Symbol : Type}
    (ts : List (State × Symbol × Direction)) :
    List (Nat × (State × Symbol × Direction)) :=
  ntmIndexedTransitionsAux 0 ts

def ntmChoiceGuardCNF
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat)
    (q : Fin (M.stateCount + 1)) (a : Option Bool) (j : Nat) : NTMCNF :=
  let c := ntmChoiceVar M x t s q a j
  [ [ntmNeg c, ntmPos (ntmStateVar M t s q)]
  , [ntmNeg c, ntmPos (ntmHeadVar M t s a)] ]

def ntmGuardChoiceClause
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat)
    (q : Fin (M.stateCount + 1)) (a : Option Bool) : NTMClause :=
  [ntmNeg (ntmStateVar M t s q), ntmNeg (ntmHeadVar M t s a)] ++
    (ntmIndexedTransitions (M.machine.transition q a)).map
      (fun p => ntmPos (ntmChoiceVar M x t s q a p.1))

def ntmAtMostOneChoiceCNF
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat)
    (q : Fin (M.stateCount + 1)) (a : Option Bool) : NTMCNF :=
  let ids := (ntmIndexedTransitions (M.machine.transition q a)).map Prod.fst
  ids.flatMap fun j =>
    ids.flatMap fun k =>
      if j < k then
        [[ntmNeg (ntmChoiceVar M x t s q a j),
          ntmNeg (ntmChoiceVar M x t s q a k)]]
      else []

def ntmStayEffectCNF
    (guard : NTMClause)
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat)
    (qNext : Fin (M.stateCount + 1))
    (write : Option Bool) : NTMCNF :=
  ntmSetStateClauses guard M t (s + 1) qNext ++
  ntmSetSymbolClauses guard (ntmHeadVar M t (s + 1)) write ++
  ntmCopyLeftAll guard M x t s ++
  ntmCopyRightAll guard M x t s

def ntmLeftEffectCNF
    (guard : NTMClause)
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat)
    (qNext : Fin (M.stateCount + 1))
    (write : Option Bool) : NTMCNF :=
  let r := ntmRadius x t
  let shiftedLeft :=
    (List.range (r - 1)).flatMap fun i =>
      ntmCopyLeftCell guard M x t s (i + 1) (s + 1) i
  let shiftedRight :=
    (List.range (r - 1)).flatMap fun i =>
      ntmCopyRightCell guard M x t s i (s + 1) (i + 1)
  ntmSetStateClauses guard M t (s + 1) qNext ++
  ntmCopySymbolClauses guard
    (ntmLeftVar M x t s 0)
    (ntmHeadVar M t (s + 1)) ++
  shiftedLeft ++
  ntmSetLeftCell guard M x t (s + 1) (r - 1) M.machine.blank ++
  ntmSetRightCell guard M x t (s + 1) 0 write ++
  shiftedRight

def ntmRightEffectCNF
    (guard : NTMClause)
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat)
    (qNext : Fin (M.stateCount + 1))
    (write : Option Bool) : NTMCNF :=
  let r := ntmRadius x t
  let shiftedLeft :=
    (List.range (r - 1)).flatMap fun i =>
      ntmCopyLeftCell guard M x t s i (s + 1) (i + 1)
  let shiftedRight :=
    (List.range (r - 1)).flatMap fun i =>
      ntmCopyRightCell guard M x t s (i + 1) (s + 1) i
  ntmSetStateClauses guard M t (s + 1) qNext ++
  ntmCopySymbolClauses guard
    (ntmRightVar M x t s 0)
    (ntmHeadVar M t (s + 1)) ++
  ntmSetLeftCell guard M x t (s + 1) 0 write ++
  shiftedLeft ++
  shiftedRight ++
  ntmSetRightCell guard M x t (s + 1) (r - 1) M.machine.blank

def ntmChoiceEffectCNF
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat)
    (q : Fin (M.stateCount + 1)) (a : Option Bool)
    (entry : Nat × (Fin (M.stateCount + 1) × Option Bool × Direction)) : NTMCNF :=
  let j := entry.1
  let tr := entry.2
  let guard := [ntmNeg (ntmChoiceVar M x t s q a j)]
  match tr with
  | (qNext, write, .stay) =>
      ntmStayEffectCNF guard M x t s qNext write
  | (qNext, write, .left) =>
      ntmLeftEffectCNF guard M x t s qNext write
  | (qNext, write, .right) =>
      ntmRightEffectCNF guard M x t s qNext write

def ntmHaltedStutterCNF
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat)
    (q : Fin (M.stateCount + 1)) (a : Option Bool) : NTMCNF :=
  let guard := [ntmNeg (ntmStateVar M t s q), ntmNeg (ntmHeadVar M t s a)]
  ntmSetStateClauses guard M t (s + 1) q ++
  ntmCopyHeadCell guard M t s (s + 1) ++
  ntmCopyLeftAll guard M x t s ++
  ntmCopyRightAll guard M x t s

def ntmActiveChoiceCNF
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat)
    (q : Fin (M.stateCount + 1)) (a : Option Bool) : NTMCNF :=
  let entries := ntmIndexedTransitions (M.machine.transition q a)
  [ntmGuardChoiceClause M x t s q a] ++
  entries.flatMap (fun p => ntmChoiceGuardCNF M x t s q a p.1) ++
  ntmAtMostOneChoiceCNF M x t s q a ++
  entries.flatMap (fun p => ntmChoiceEffectCNF M x t s q a p)

def ntmTransitionCaseCNF
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat)
    (q : Fin (M.stateCount + 1)) (a : Option Bool) : NTMCNF :=
  if M.machine.accepting q || M.machine.rejecting q then
    ntmHaltedStutterCNF M x t s q a
  else
    ntmActiveChoiceCNF M x t s q a

def ntmTransitionStepCNF
    (M : PolyNTMCandidate) (x : BitString) (t s : Nat) : NTMCNF :=
  (List.ofFn fun q : Fin (M.stateCount + 1) =>
    ntmAlphabet.flatMap fun a =>
      ntmTransitionCaseCNF M x t s q a).flatten

def ntmTransitionsCNF
    (M : PolyNTMCandidate) (x : BitString) (t : Nat) : NTMCNF :=
  (List.range t).flatMap fun s =>
    ntmTransitionStepCNF M x t s

def ntmAcceptingStateLits
    (M : PolyNTMCandidate) (t : Nat) : NTMClause :=
  (List.ofFn fun q : Fin (M.stateCount + 1) => q).filterMap fun q =>
    if M.machine.accepting q = true then
      some (ntmPos (ntmStateVar M t t q))
    else none

def ntmFinalAcceptanceCNF
    (M : PolyNTMCandidate) (t : Nat) : NTMCNF :=
  [ntmAcceptingStateLits M t]

def boundedExecTableauCNF_NTM
    (M : PolyNTMCandidate) (x : BitString) (t : Nat) : NTMCNF :=
  ntmInitialCNF M x t ++
  ntmTransitionsCNF M x t ++
  ntmFinalAcceptanceCNF M t

def boundedExecCircuit_NTM
    (M : PolyNTMCandidate) (x : BitString) (t : Nat) : Circuit :=
  ntmCNFCircuit (boundedExecTableauCNF_NTM M x t)

end PNPNTMTableauEncoding
end Real
end MCore
namespace MCore.Real.P02DeterministicRejectionTableau
open CanonicalFinalProof CanonicalPSubsetNP PNPNTMTableauEncoding CircuitK1 CanonicalCircuitBits
def complementToNTM
    (M : PolyDTMCandidate) :
    NTM (Fin (M.stateCount + 1)) (Option Bool) :=
  let B := CanonicalPSubsetNP.toNTM M
  { initial := B.initial
    blank := B.blank
    transition := B.transition
    accepting := B.rejecting
    rejecting := B.accepting }
def complementCandidate
    (M : PolyDTMCandidate) :
    PolyNTMCandidate :=
  { stateCount := M.stateCount
    machine := complementToNTM M
    blank_none := M.blank_none
    timeBound := M.timeBound
    time_poly := M.time_poly }
def boundedRejectCircuit_DTM
    (M : PolyDTMCandidate)
    (x : BitString)
    (t : Nat) : Circuit :=
  boundedExecCircuit_NTM (complementCandidate M) x t

end MCore.Real.P02DeterministicRejectionTableau
namespace MCore.Real.P02SemanticSelfSubstitution
open CanonicalFinalProof CanonicalCircuitBits P02DeterministicRejectionTableau
def rejectCode
    (M : PolyDTMCandidate)
    (x : BitString) : BitString :=
  encodeCircuit
    (boundedRejectCircuit_DTM M x (M.timeBound x.length))
def OwnClockHalts
    (M : PolyDTMCandidate)
    (x : BitString) : Prop :=
  M.machine.HaltsWithin
    (M.timeBound x.length)
    (initialTMConfig M.machine x)
def observedBit
    (M : PolyDTMCandidate)
    (x : BitString) : Bool :=
  M.accepting
    (M.machine.run
      (M.timeBound x.length)
      (initialTMConfig M.machine x)).state

end MCore.Real.P02SemanticSelfSubstitution
namespace MCore.Real.P02FiniteClockNormalization
open CanonicalFinalProof
noncomputable def clockCoeff (M : PolyDTMCandidate) : Nat :=
  Classical.choose M.time_poly

noncomputable def clockExp (M : PolyDTMCandidate) : Nat :=
  Classical.choose (Classical.choose_spec M.time_poly)

end MCore.Real.P02FiniteClockNormalization
namespace MCore.Real.P02FiniteCandidateDescription
open CanonicalFinalProof CanonicalCircuitBits P02FiniteClockNormalization
def encodeBool : Bool → BitString
  | false => [false]
  | true => [true]

def encodeOptionBool : Option Bool → BitString
  | none => [false, false]
  | some false => [false, true]
  | some true => [true, false]

def encodeDirection : Direction → BitString
  | .left => [false, false]
  | .stay => [false, true]
  | .right => [true, false]

def encodeState {n : Nat} (q : Fin (n + 1)) : BitString :=
  encodeNat q.val

def encodeTransitionEntry
    {n : Nat}
    (q : Fin (n + 1))
    (a : Option Bool)
    (tr : Fin (n + 1) × Option Bool × Direction) : BitString :=
  encodeState q ++
  encodeOptionBool a ++
  encodeState tr.1 ++
  encodeOptionBool tr.2.1 ++
  encodeDirection tr.2.2

def transitionTable
    (M : PolyDTMCandidate) :
    List (Fin (M.stateCount + 1) × Option Bool ×
      (Fin (M.stateCount + 1) × Option Bool × Direction)) :=
  (List.ofFn fun q : Fin (M.stateCount + 1) => q).flatMap fun q =>
    [none, some false, some true].map fun a =>
      (q, a, M.machine.transition q a)

def acceptingTable
    (M : PolyDTMCandidate) :
    List (Fin (M.stateCount + 1) × Bool) :=
  (List.ofFn fun q : Fin (M.stateCount + 1) => q).map fun q =>
    (q, M.accepting q)

def encodeTransitionTable
    (M : PolyDTMCandidate) : BitString :=
  (transitionTable M).flatMap fun e =>
    encodeTransitionEntry e.1 e.2.1 e.2.2

def encodeAcceptingTable
    (M : PolyDTMCandidate) : BitString :=
  (acceptingTable M).flatMap fun e =>
    encodeState e.1 ++ encodeBool e.2

noncomputable def candidateCode
    (M : PolyDTMCandidate) : BitString :=
  encodeNat M.stateCount ++
  encodeState M.machine.initial ++
  encodeTransitionTable M ++
  encodeAcceptingTable M ++
  encodeNat (clockCoeff M) ++
  encodeNat (clockExp M)

end MCore.Real.P02FiniteCandidateDescription
namespace MCore.Real.P02DiagonalNoShortcut
open CanonicalFinalProof P02SemanticSelfSubstitution P02FiniteCandidateDescription
def CandidateCodeSemanticFixedPoint : Prop :=
  ∀ M : PolyDTMCandidate,
    (∀ y : BitString, OwnClockHalts M y) →
      observedBit M (rejectCode M (candidateCode M)) =
        observedBit M (candidateCode M)

end MCore.Real.P02DiagonalNoShortcut
namespace MCore.Real.P02UserFinalClosureProbe
open CanonicalFinalProof P02SemanticSelfSubstitution P02FiniteCandidateDescription
noncomputable def diagonalWitness (M : PolyDTMCandidate) : BitString :=
  candidateCode M

/-- Exact missing law required by the user's final step. -/
def DiagonalFixedPointLaw : Prop :=
  ∀ M : PolyDTMCandidate,
    (∀ y : BitString, OwnClockHalts M y) →
      observedBit M (rejectCode M (diagonalWitness M)) =
        observedBit M (diagonalWitness M)
theorem diagonal_fixedPoint_law_iff_existing_frontier :
    DiagonalFixedPointLaw ↔ P02DiagonalNoShortcut.CandidateCodeSemanticFixedPoint := by
  rfl

end MCore.Real.P02UserFinalClosureProbe
namespace MCore.Real.P02TerminalHabitantCycle
open P02DiagonalNoShortcut
abbrev Endpoint : Prop := CandidateCodeSemanticFixedPoint
abbrev Gap : Prop := Endpoint
abbrev Habitant : Prop := Gap
abbrev Inhabitant : Prop := Habitant

end MCore.Real.P02TerminalHabitantCycle
namespace MCore.Real.RepresentativePrefixCounterexample

open CanonicalFinalProof
open CanonicalCircuitBits
open P02SemanticSelfSubstitution
open P02FiniteCandidateDescription

/-- Four-state prefix recognizer: accepts precisely inputs starting with 11.
    Every input halts after at most two steps, including the empty input. -/
def prefixMachine : TM (Fin 4) (Option Bool) :=
  { initial := 0
    blank := none
    transition := fun q symbol =>
      if q = 0 then
        match symbol with
        | some true => (1, some true, .right)
        | _ => (2, symbol, .stay)
      else if q = 1 then
        match symbol with
        | some true => (3, some true, .stay)
        | _ => (2, symbol, .stay)
      else
        (q, symbol, .stay)
    halting := fun q => (q == 2) || (q == 3) }

def prefixClock : TimeBound := fun _ => 2

theorem prefixClock_poly : PolynomialTimeBound prefixClock := by
  refine ⟨2, 0, ?_⟩
  intro n
  simp [prefixClock]

def prefixCandidate : PolyDTMCandidate :=
  { stateCount := 3
    machine := prefixMachine
    blank_none := rfl
    accepting := fun q => q == 3
    timeBound := prefixClock
    time_poly := prefixClock_poly }

theorem prefix_total : ∀ x : BitString, OwnClockHalts prefixCandidate x := by
  intro x
  cases x with
  | nil => rfl
  | cons b xs =>
    cases xs with
    | nil => cases b <;> rfl
    | cons c rest => cases b <;> cases c <;> rfl

theorem accepts_11 (xs : BitString) :
    observedBit prefixCandidate (true :: true :: xs) = true := by
  rfl

theorem rejects_0 (xs : BitString) :
    observedBit prefixCandidate (false :: xs) = false := by
  rfl

theorem rejects_10 (xs : BitString) :
    observedBit prefixCandidate (true :: false :: xs) = false := by
  rfl

/-- The finite machine description starts with encodeNat 3 = 1110.
    The proof observes only the first two symbols, so the noncomputable
    choice of clock envelope at the end of the description is irrelevant. -/
theorem candidate_description_accepted :
    observedBit prefixCandidate (candidateCode prefixCandidate) = true := by
  rfl

/-- Every circuit constructor has a three-bit tag from
    000, 001, 010, 011, 100, 101; no circuit begins with 11.
    No tableau computation or finite search is needed. -/
theorem encoded_circuit_rejected (c : CircuitK1.Circuit) :
    observedBit prefixCandidate (encodeCircuit c) = false := by
  cases c with
  | input i => rfl
  | const b => cases b <;> rfl
  | not c => rfl
  | and a b => rfl
  | or a b => rfl

theorem rejection_tableau_rejected (x : BitString) :
    observedBit prefixCandidate (rejectCode prefixCandidate x) = false := by
  unfold rejectCode
  exact encoded_circuit_rejected _

/-- New unconditional counterexample to the exact row-638 producer.
    This refutes the proposed semantic self-code law, not P versus NP. -/
theorem rep638_refuted :
    ¬ P02DiagonalNoShortcut.CandidateCodeSemanticFixedPoint := by
  intro h
  have hc := h prefixCandidate prefix_total
  rw [rejection_tableau_rejected, candidate_description_accepted] at hc
  cases hc

theorem diagonalFixedPointLaw_refuted :
    ¬ P02UserFinalClosureProbe.DiagonalFixedPointLaw :=
  fun h => rep638_refuted
    (P02UserFinalClosureProbe.diagonal_fixedPoint_law_iff_existing_frontier.mp h)

#print axioms MCore.Real.RepresentativePrefixCounterexample.prefix_total
#print axioms MCore.Real.RepresentativePrefixCounterexample.candidate_description_accepted
#print axioms MCore.Real.RepresentativePrefixCounterexample.encoded_circuit_rejected
#print axioms MCore.Real.RepresentativePrefixCounterexample.rep638_refuted
#print axioms MCore.Real.RepresentativePrefixCounterexample.diagonalFixedPointLaw_refuted

end MCore.Real.RepresentativePrefixCounterexample

namespace MCore.Real.RepresentativePrefixCounterexample
theorem endpoint_refuted : ¬ P02TerminalHabitantCycle.Endpoint := rep638_refuted
theorem gap_refuted : ¬ P02TerminalHabitantCycle.Gap := rep638_refuted
theorem habitant_refuted : ¬ P02TerminalHabitantCycle.Habitant := rep638_refuted
theorem inhabitant_refuted : ¬ P02TerminalHabitantCycle.Inhabitant := rep638_refuted
#print axioms endpoint_refuted
#print axioms gap_refuted
#print axioms habitant_refuted
#print axioms inhabitant_refuted
end MCore.Real.RepresentativePrefixCounterexample
