import MCore.Hardening.SSEWitnessConstruction
import MCore.Real.P02BoundedOpenMathRefutation

namespace MCore.Hardening.SSEWitnessConstructionRefutation
open MCore.Real MCore.Real.CanonicalFinalProof MCore.Real.CanonicalCircuitBits
open MCore.Real.P02KleeneBridge MCore.Real.P02CookLevinFromBoundedExec
open MCore.Real.P02BoundedOpenMathRefutation
open MCore.Hardening.SSEWitnessConstruction

theorem no_sameInputTransport (M : PolyDTMCandidate) (K : EffectiveDiagonalCompiler M) :
    ¬ Nonempty (SameInputTransport M K) := by
  rintro ⟨S⟩
  obtain ⟨c,hc⟩ := kleene_fixed_point K
  have h := S.same_input_of_fixed c hc
  have hlen := rejectCircuit_strictly_expands M (S.selfInput c)
  rw [← h] at hlen
  exact Nat.lt_irrefl _ hlen

theorem row2083_refuted : ¬ Nonempty Construction := by
  rintro ⟨C⟩
  exact no_sameInputTransport zeroCandidate (C.compiler zeroCandidate)
    ⟨C.sameInput zeroCandidate⟩

#print axioms no_sameInputTransport
#print axioms row2083_refuted
end MCore.Hardening.SSEWitnessConstructionRefutation
