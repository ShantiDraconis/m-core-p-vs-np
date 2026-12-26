import MCore.Real.P01ExactVerifierCanonicalRun
import MCore.Real.P01RawRecursiveBudget
import MCore.Real.P01CheckedVerifierManualFiniteState
import MCore.Real.P01CheckedVerifierRun
import MCore.Real.P01DirectVerifierInhabitant

namespace MCore
namespace Real
namespace P01CanonicalPolynomialClose

open CanonicalFinalProof
open CircuitK1
open CanonicalCircuitBits
open CanonicalSATWitness
open CanonicalSATVerifier
open P01CNFMode
open P01EncodedStackEvaluator
open P01EvalCursorMachine
open P01CheckedEvalRunLoopNTM
open P01CheckedVerifierCompositeNTM
open P01CheckedVerifierManualFiniteState
open P01CheckedVerifierInvariant
open P01CheckedVerifierGlobalBudget
open P01ExactBoundedCircuitProducer
open P01NTMRunLaws
open P01WitnessPreservingPrep
open P01DirectVerifierInhabitant
open P01CheckedEvalRunBoundedCertificate P01GuessedWitnessRelation P01ExactVerifierCanonicalRun P01ExactVerifierGlobalBudget

/-- Conservative cubic bound for the complete valid-CNF physical verifier. -/
def canonicalVerifierTimeBound : TimeBound :=
  fun n => 16384 * (n + 1) ^ 3

theorem canonicalVerifierTimeBound_poly :
    PolynomialTimeBound canonicalVerifierTimeBound := by
  exact ⟨16384, 3, fun n => Nat.le_refl _⟩

theorem checkedCircuitBudget_le_cubic
    (phi : Circuit) :
    checkedCircuitBudget phi (encodeCircuit phi).length
      ≤ 8192 * ((encodeCircuit phi).length + 1) ^ 3 := by
  have h := checkedCircuitBudget_le_exact_global (encodeCircuit phi).length phi (Nat.le_refl _)
  omega

theorem scan_prefix_le_cubic (n : Nat) :
    n + 3 ≤ 8192 * (n + 1) ^ 3 := by
  have h := scan_entry_le_exact_allowance n
  have hsq := P01RawRecursiveBudget.square_le_cube n
  omega

/-- Valid canonical CNF input reaches the correct terminal state within the
    explicit global cubic bound. -/
theorem valid_cnf_reaches_terminal_within
    (witness : BitString)
    (phi : Circuit)
    (hmode : modeCheck .cnf phi = true)
    (hlen : varBound phi ≤ witness.length) :
    ∃ terminal : P01CheckedVerifierCompositeNTM.CheckedVerifierConfig,
      terminal ∈ checkedVerifierMachine.runBranches
        (canonicalVerifierTimeBound (encodeCircuit phi).length)
        [{ state := checkedVerifierMachine.initial,
           tape := preparedTape witness (encodeCircuit phi) }] ∧
      Halted checkedVerifierMachine terminal ∧
      (checkedVerifierMachine.accepting terminal.state = true ↔
        VerifyBits (encodeCircuit phi) witness) := by
  obtain ⟨m, hm, tape, hreach⟩ :=
    prepared_cnf_reaches_semantic_final_within_exact_global
      (witnessAssignment witness) witness phi hmode hlen (by intro i hi; rfl)
  let terminal : P01CheckedVerifierCompositeNTM.CheckedVerifierConfig :=
    { state := .eval (.final (evalCircuit (witnessAssignment witness) phi)), tape := tape }
  have hhalt : Halted checkedVerifierMachine terminal := by
    unfold terminal Halted
    cases hval : evalCircuit (witnessAssignment witness) phi <;>
      simp [checkedVerifierMachine, checkedEvalRunLoopMachine, hval]
  let T := canonicalVerifierTimeBound (encodeCircuit phi).length
  have hle : m ≤ T := by
    unfold T canonicalVerifierTimeBound
    unfold checkedVerifierExactTimeBound at hm
    omega
  have hp := mem_runBranches_persist checkedVerifierMachine m (T-m)
    [{ state := checkedVerifierMachine.initial, tape := preparedTape witness (encodeCircuit phi) }]
    terminal hreach hhalt
  have heq : m+(T-m)=T := by omega
  rw [heq] at hp
  refine ⟨terminal, hp, hhalt, ?_⟩
  have hcnf : IsCNF phi := (modeCheck_cnf_iff phi).1 hmode
  cases hval : evalCircuit (witnessAssignment witness) phi <;>
    simp [terminal, checkedVerifierMachine, checkedEvalRunLoopMachine, verifyBits_encode_iff,
      witnessAssignment, hcnf, hval]

#print axioms MCore.Real.P01CanonicalPolynomialClose.checkedCircuitBudget_le_cubic
#print axioms MCore.Real.P01CanonicalPolynomialClose.valid_cnf_reaches_terminal_within

end P01CanonicalPolynomialClose
end Real
end MCore
