import MCore.Real.P02DiagonalNoShortcut
import MCore.Real.P02UserFinalClosureProbe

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
