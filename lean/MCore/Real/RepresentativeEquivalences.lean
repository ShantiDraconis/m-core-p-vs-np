import MCore.Real.P02FiniteDescriptorResidualCore
import MCore.Real.P02SemanticTransformerDichotomy
import MCore.Real.P02TotalCandidateSemanticCore
import MCore.Real.PNPMaterialNPClosed
import MCore.Real.P02G2CounterexampleAttack
import MCore.Real.P02RejectionImageEscape
import MCore.Real.P02UserFinalClosureProbe

namespace MCore.Real.RepresentativeEquivalences

open CanonicalFinalProof

/-- These are exact equivalences of live propositions, not their inhabitants. -/
theorem rep671_iff_rep672 :
    P02FiniteDescriptorResidualCore.FiniteDescriptorResidual ↔
      P02SemanticTransformerDichotomy.ConstantPatternSemanticCore :=
  P02FiniteDescriptorResidualCore.residual_iff_universalFailure.trans
    P02SemanticTransformerDichotomy.constant_pattern_core_iff_universal_failure.symm

theorem rep672_iff_rep706 :
    P02SemanticTransformerDichotomy.ConstantPatternSemanticCore ↔
      P02TotalCandidateSemanticCore.TotalCandidateSemanticCore :=
  P02SemanticTransformerDichotomy.constant_pattern_core_iff_total_semantic_core

theorem rep706_iff_rep661 :
    P02TotalCandidateSemanticCore.TotalCandidateSemanticCore ↔
      ¬ InP PNPMaterialInhabitant.CanonicalSATBits := by
  constructor
  · intro h
    exact universal_failure_implies_not_in_p
      (P02TotalCandidateSemanticCore.total_semantic_core_iff_universal_failure.mp h)
  · intro h
    exact P02TotalCandidateSemanticCore.total_semantic_core_iff_universal_failure.mpr
      (not_in_p_implies_universal_failure h)

theorem rep2738_iff_rep661 :
    P02G2CounterexampleAttack.COUNTEREXAMPLE_MATERIAL_OPEN_MATH ↔
      ¬ InP PNPMaterialInhabitant.CanonicalSATBits := by
  constructor
  · rintro ⟨pick, hpick⟩
    exact universal_failure_implies_not_in_p (fun M => ⟨pick M, hpick M⟩)
  · intro h
    classical
    have hf : UniversalFailure PNPMaterialInhabitant.CanonicalSATBits :=
      not_in_p_implies_universal_failure h
    exact ⟨fun M => Classical.choose (hf M), fun M => Classical.choose_spec (hf M)⟩

/-- Same canonical bit language, candidate clock and rejection transform. -/
theorem rep645_iff_rep2519 :
    P02RejectionImageEscape.RejectImageEscape ↔
      P02UserFinalClosureProbe.ProposedEndpoint :=
  Iff.rfl

#print axioms MCore.Real.RepresentativeEquivalences.rep671_iff_rep672
#print axioms MCore.Real.RepresentativeEquivalences.rep672_iff_rep706
#print axioms MCore.Real.RepresentativeEquivalences.rep706_iff_rep661
#print axioms MCore.Real.RepresentativeEquivalences.rep2738_iff_rep661
#print axioms MCore.Real.RepresentativeEquivalences.rep645_iff_rep2519

end MCore.Real.RepresentativeEquivalences
