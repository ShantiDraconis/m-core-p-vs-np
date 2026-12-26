import MCore.Real.P01ExactVerifierCanonicalRun

namespace MCore.Real.InvalidCanonicalLegacyBound

open CanonicalFinalProof CircuitK1 CanonicalCircuitBits CanonicalSATVerifier CanonicalSATWitness
open P01CNFMode P01WitnessPreservingPrep P01CheckedVerifierCompositeNTM
open P01ExactVerifierGlobalBudget P01ExactVerifierCanonicalRun
open P01DirectVerifierInhabitant P01NTMRunLaws P01GuessedWitnessRelation

/-- The canonical-invalid field of the older PhysicalRejectResidual signature,
at its exact cubic constant 16384, follows from the later checked cubic proof
with constant 8192; malformedRaw is not claimed. -/
theorem invalid_canonical_at_legacy_bound
    (witness : BitString) (phi : Circuit)
    (hlen : varBound phi ≤ witness.length)
    (hinvalid : modeCheck .cnf phi = false) :
    checkedVerifierMachine.HaltsWithin
        (16384 * ((encodeCircuit phi).length + 1)^3)
        { state := checkedVerifierMachine.initial,
          tape := preparedTape witness (encodeCircuit phi) } ∧
    ¬ checkedVerifierMachine.AcceptsWithin
        (16384 * ((encodeCircuit phi).length + 1)^3)
        { state := checkedVerifierMachine.initial,
          tape := preparedTape witness (encodeCircuit phi) } := by
  let c : Configuration CheckedVerifierState (Option Bool) :=
    { state := checkedVerifierMachine.initial,
      tape := preparedTape witness (encodeCircuit phi) }
  let T := checkedVerifierExactTimeBound (encodeCircuit phi).length
  let U := 16384 * ((encodeCircuit phi).length + 1)^3
  have hTU : T ≤ U := by
    unfold T U checkedVerifierExactTimeBound
    exact Nat.mul_le_mul_right _ (by decide)
  have hH : checkedVerifierMachine.HaltsWithin T c :=
    prepared_canonical_halts_within_exact_global witness phi hlen
  have hN : ¬ checkedVerifierMachine.AcceptsWithin T c := by
    intro ha
    have hv := (prepared_canonical_accepts_iff_exact_global witness phi hlen).mp ha
    have hc := (verifyBits_encode_iff phi witness).mp hv
    have htrue := (modeCheck_cnf_iff phi).2 hc.1
    rw [hinvalid] at htrue
    contradiction
  refine ⟨haltsWithin_mono_le checkedVerifierMachine T U c hTU hH, ?_⟩
  intro hacc
  rcases hacc with ⟨z, hz, hzacc⟩
  have hh : Halted checkedVerifierMachine z :=
    halted_of_accepting checkedVerifierMachine z hzacc
  exact hN ⟨z, mem_of_haltsWithin checkedVerifierMachine T U c z hH hz hh, hzacc⟩

#print axioms invalid_canonical_at_legacy_bound
end MCore.Real.InvalidCanonicalLegacyBound
