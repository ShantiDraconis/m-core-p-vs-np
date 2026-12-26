import MCore.Real.P01RawCubicConsumer

namespace MCore.Real.P01RawCubicConsumer

open CanonicalFinalProof CanonicalCircuitBits P01GuessedWitnessRelation
open P01WitnessPreservingPrep P01CheckedVerifierCompositeNTM
open P01ExactVerifierGlobalBudget P01IntegratedAssembly P01NTMRunLaws

/-- This is independent of the choice of finite control encoding. In particular,
the historical Fintype.equivFin encoding can use this theorem after its own
inverse lemma is imported. The theorem is not a claim that the old and new
control code numbers are definitionally equal. -/
theorem total_for_any_relabel {S : Type}
    (encode : CheckedVerifierState → S)
    (decode : S → CheckedVerifierState)
    (hinverse : ∀ q, decode (encode q) = q)
    (bs w : BitString) (hw : w.length = bs.length) :
    (relabel checkedVerifierMachine encode decode).HaltsWithin
      (checkedVerifierExactTimeBound bs.length)
      { state := (relabel checkedVerifierMachine encode decode).initial,
        tape := preparedTape w bs } ∧
    ((relabel checkedVerifierMachine encode decode).AcceptsWithin
      (checkedVerifierExactTimeBound bs.length)
      { state := (relabel checkedVerifierMachine encode decode).initial,
        tape := preparedTape w bs } ↔ VerifyBits bs w) := by
  have h := P01VerifierPhaseMinCut.checked_total_of_raw_source_closure row2764_exact bs w hw
  let c := P01VerifierPhaseMinCut.checkedVerifierStart bs w
  change (relabel checkedVerifierMachine encode decode).HaltsWithin _ (liftConfig encode c) ∧
    ((relabel checkedVerifierMachine encode decode).AcceptsWithin _ (liftConfig encode c) ↔ _)
  exact ⟨(relabel_haltsWithin_iff checkedVerifierMachine encode decode hinverse
      (checkedVerifierExactTimeBound bs.length) c).2 h.1,
    (relabel_acceptsWithin_iff checkedVerifierMachine encode decode hinverse
      (checkedVerifierExactTimeBound bs.length) c).trans h.2⟩

#print axioms total_for_any_relabel
end MCore.Real.P01RawCubicConsumer
