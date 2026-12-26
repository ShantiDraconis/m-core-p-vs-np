import MCore.Real.P02SameInputOnlyFrontier
import MCore.Hardening.SSEWitnessConstructionRefutation
namespace MCore.Real.P02SameInputCoreRefutation
open P02SameInputOnlyFrontier P02BoundedOpenMathRefutation
open MCore.Hardening.SSEWitnessConstructionRefutation
theorem row1730_refuted : ¬ Nonempty SameInputCore := by
  rintro ⟨S⟩
  exact no_sameInputTransport zeroCandidate (S.compiler zeroCandidate)
    ⟨S.transport zeroCandidate⟩
theorem row2727_refuted : ¬ SameInputCoreGap := row1730_refuted
#print axioms row1730_refuted
#print axioms row2727_refuted
end MCore.Real.P02SameInputCoreRefutation
