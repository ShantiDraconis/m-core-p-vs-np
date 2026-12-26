import MCore.Real.P01VerifierResidualClose
import MCore.Real.P01RawCubicTotalizationProducer
import MCore.Real.InvalidCanonicalLegacyBound

namespace MCore.Real.P01RawCubicConsumer

open CanonicalFinalProof P01WitnessPreservingPrep
open P01CheckedVerifierCompositeNTM P01CanonicalPolynomialClose
open P01ExactVerifierGlobalBudget P01RawDeadEnd P01NTMRunLaws

theorem row2819_exact : P01VerifierResidual.PhysicalRejectResidual where
  invalidCanonical := InvalidCanonicalLegacyBound.invalid_canonical_at_legacy_bound
  malformedRaw := by
    intro w bs hw hdec
    obtain ⟨hh, hn⟩ := P01RawCubicTotalizationProducer.decodeCircuit_none_fail_closed_raw bs w hw hdec
    let c : Configuration CheckedVerifierState (Option Bool) :=
      { state := checkedVerifierMachine.initial, tape := preparedTape w bs }
    have hle : checkedVerifierExactTimeBound bs.length ≤ canonicalVerifierTimeBound bs.length := by
      unfold checkedVerifierExactTimeBound canonicalVerifierTimeBound
      omega
    exact ⟨haltsWithin_mono_le checkedVerifierMachine _ _ c hle hh,
      not_acceptsWithin_mono_after_halt _ _ c hle hh hn⟩

theorem row2819_consumer : P01FinalCertificate.P01ConstructionGap :=
  P01VerifierResidual.p01ConstructionGap_of_physicalRejectResidual row2819_exact

#print axioms row2819_exact
#print axioms row2819_consumer

end MCore.Real.P01RawCubicConsumer
