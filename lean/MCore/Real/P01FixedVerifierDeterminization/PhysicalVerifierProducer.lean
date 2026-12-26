import MCore.Real.P01FixedVerifierDeterminization.DeterministicVerifier
import MCore.Real.P01ExactVerifierCanonicalRun

set_option maxHeartbeats 2000000
namespace MCore.Real.P01FixedVerifierDeterminization
open MCore.CircuitK1 CanonicalFinalProof CanonicalCircuitBits CanonicalSATWitness CanonicalSATVerifier
open P01CheckedVerifierCompositeNTM P01CheckedVerifierManualFiniteState P01ExactVerifierCanonicalRun
open P01ExactVerifierGlobalBudget P01WitnessPreservingPrep P01GuessedWitnessRelation

theorem concrete_fin_deterministic :
    ∀ q a, (checkedVerifierFinMachine.transition q a).length ≤ 1 := by
  intro q a
  simpa [checkedVerifierFinMachine,P01IntegratedAssembly.relabel] using
    (P01CheckedVerifierDeterminism.checkedVerifier_transition_length_le_one
      (checkedVerifierStateDecode q) a)

theorem verified_bits_iff_witness (φ : Circuit) (w : SATWitness φ) :
    VerifyBits (encodeCircuit φ) (witnessBits w) ↔ verifyWitness φ w = true := by
  have he :
      evalCircuit (fun i => (witnessBits w).getD i false) φ =
        evalCircuit (assignmentOfWitness φ w) φ := by
    apply evalCircuit_eq_of_agree_below
    intro i hi
    simp [witnessBits,assignmentOfWitness,hi,List.getD_eq_getElem?_getD]
  rw [verifyWitness_correct]
  unfold SATWitnessAccepts VerifyBits
  constructor
  · rintro ⟨ψ,hdec,hcnf,hval⟩
    rw [decodeCircuit_encode] at hdec
    have h := Option.some.inj hdec
    subst ψ
    exact ⟨hcnf,he.symm ▸ hval⟩
  · rintro ⟨hcnf,hval⟩
    exact ⟨φ,decodeCircuit_encode φ,hcnf,he ▸ hval⟩

theorem concrete_fin_halts (φ : Circuit) (w : SATWitness φ) :
    checkedVerifierFinMachine.HaltsWithin
      (checkedVerifierExactTimeBound (encodeCircuit φ).length)
      { state := checkedVerifierFinMachine.initial,
        tape := preparedTape (witnessBits w) (encodeCircuit φ) } := by
  have h := prepared_canonical_halts_within_exact_global
    (witnessBits w) φ (by simp [witnessBits_length])
  let c : Configuration CheckedVerifierState (Option Bool) :=
    { state := checkedVerifierMachine.initial, tape := preparedTape (witnessBits w) (encodeCircuit φ) }
  change checkedVerifierFinMachine.HaltsWithin _ (P01NTMRunLaws.liftConfig checkedVerifierStateEncode c)
  exact (checkedVerifierFinMachine_haltsWithin_iff _ c).mpr h

theorem concrete_fin_correct (φ : Circuit) (w : SATWitness φ) :
    checkedVerifierFinMachine.AcceptsWithin
      (checkedVerifierExactTimeBound (encodeCircuit φ).length)
      { state := checkedVerifierFinMachine.initial,
        tape := preparedTape (witnessBits w) (encodeCircuit φ) } ↔
      verifyWitness φ w = true := by
  have h := prepared_canonical_accepts_iff_exact_global
    (witnessBits w) φ (by simp [witnessBits_length])
  let c : Configuration CheckedVerifierState (Option Bool) :=
    { state := checkedVerifierMachine.initial, tape := preparedTape (witnessBits w) (encodeCircuit φ) }
  change checkedVerifierFinMachine.AcceptsWithin _ (P01NTMRunLaws.liftConfig checkedVerifierStateEncode c) ↔ _
  exact (checkedVerifierFinMachine_acceptsWithin_iff _ c).trans
    (h.trans (verified_bits_iff_witness φ w))

/-- Actual fixed finite-control deterministic verifier. The canonical-only
contract needs the existing exact cubic clock, not a raw malformed-input
hypothesis or an input-dependent machine. -/
def row2577_exact : P01FullVerifierMachine.FullVerifierCertificate where
  stateCount := checkedVerifierStateCount + 1
  machine := detMachine checkedVerifierFinMachine
  blank_none := checkedVerifierFinMachine_blank
  accepting := detAccepting checkedVerifierFinMachine
  timeBound := checkedVerifierExactTimeBound
  time_poly := checkedVerifierExactTimeBound_poly
  halts := by
    intro φ w
    exact det_halts_of_ntm_halts checkedVerifierFinMachine concrete_fin_deterministic _ _
      (concrete_fin_halts φ w)
  correct := by
    intro φ w
    exact (det_accept_iff checkedVerifierFinMachine concrete_fin_deterministic _ _).trans
      (concrete_fin_correct φ w)

def row2805_exact : P01FullVerifierPhysical.PhysicalVerifierRealization where
  stateCount := row2577_exact.stateCount
  machine := row2577_exact.machine
  blank_none := row2577_exact.blank_none
  accepting := row2577_exact.accepting
  timeBound := row2577_exact.timeBound
  time_poly := row2577_exact.time_poly
  halts := row2577_exact.halts
  physical_eq_logical := row2577_exact.correct

#print axioms row2577_exact
#print axioms row2805_exact
end MCore.Real.P01FixedVerifierDeterminization
