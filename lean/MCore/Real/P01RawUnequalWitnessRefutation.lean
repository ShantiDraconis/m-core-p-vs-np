import MCore.Real.P01RawCubicTotalizationProducer
import MCore.Real.P01RawGlobalMinCut

namespace MCore.Real.P01RawUnequalWitnessRefutation
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
open CanonicalFinalProof CanonicalCircuitBits P01CheckedVerifierCompositeNTM
open P01WitnessPreservingPrep P01NTMRunLaws P01ExactVerifierGlobalBudget

/-- AND with one input(0) left child and no right child, hence malformed. -/
def malformed : BitString := [true,false,false,false,false,false,false]
def start : Configuration CheckedVerifierState (Option Bool) :=
  {state := checkedVerifierMachine.initial, tape := preparedTape [] malformed}

def loopState : CheckedVerifierState :=
  .eval (.need .cnf (.input (.read .frameStack .finalSepNoMoved)))

def loopConfig (k : Nat) : Configuration CheckedVerifierState (Option Bool) :=
  { state := loopState, tape := ⟨[], none, List.replicate k none ++ [some true,some false,some false,none]⟩ }

theorem decode_none : decodeCircuit malformed = none := by rfl

theorem reach_loop : checkedVerifierMachine.runBranches 100 [start] = [loopConfig 43] := by rfl

theorem loop_not_halted (k : Nat) : ¬ Halted checkedVerifierMachine (loopConfig k) := by
  simp [Halted, loopConfig, loopState, checkedVerifierMachine,
    P01CheckedEvalRunLoopNTM.checkedEvalRunLoopMachine]

theorem loop_successor (k : Nat) :
    checkedVerifierMachine.successors (loopConfig k) = [loopConfig (k+1)] := by
  simp [loopConfig, loopState, checkedVerifierMachine,
    P01CheckedEvalRunLoopNTM.checkedEvalRunLoopMachine,
    P01NeedExprCompositeNTM.needExprCompositeMachine,
    P01InputNodeCompositeNTM.inputNodeCompositeMachine,
    P01WitnessIndexedReadPreserving.preservingReadMachine,
    NTM.successors, NTM.stepBranch, Tape.write, Tape.move, checkedEvalEmbed, P01CheckedEvalRunLoopNTM.inputCheckedEmbed,
    List.replicate_succ]

theorem remain_loop (n k : Nat) :
    checkedVerifierMachine.runBranches n [loopConfig k] = [loopConfig (k+n)] := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [runBranches_singleton_active _ _ _ (loop_not_halted k), loop_successor, ih]
    congr 2
    omega

theorem not_halts_at_exact_budget :
    ¬ checkedVerifierMachine.HaltsWithin
      (checkedVerifierExactTimeBound malformed.length) start := by
  intro hh
  have heq : checkedVerifierExactTimeBound malformed.length =
    100 + (checkedVerifierExactTimeBound malformed.length - 100) := by decide
  rw [NTM.HaltsWithin, heq, runBranches_add, reach_loop, remain_loop] at hh
  have h := hh (loopConfig (43 + (checkedVerifierExactTimeBound malformed.length - 100))) (by simp)
  exact loop_not_halted _ (by unfold Halted; simpa [Bool.or_eq_true] using h)

theorem row2158_refuted : ¬ P01RawGlobalMinCut.P01RawMechanicalMinCut := by
  rintro ⟨R⟩
  exact not_halts_at_exact_budget (R.halts malformed [] decode_none)

#print axioms row2158_refuted

#print axioms decode_none
#print axioms reach_loop
#print axioms remain_loop
#print axioms not_halts_at_exact_budget
end MCore.Real.P01RawUnequalWitnessRefutation
