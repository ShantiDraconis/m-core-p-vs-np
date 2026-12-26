import MCore.Real.P02ExtensionalCoreAfterCookLevin
import MCore.Real.ExactBoundedRouteRefutation

namespace MCore.Real.ExactExtensionalRouteRefutation
open CanonicalFinalProof CanonicalCircuitBits
open P02ExtensionalCoreAfterCookLevin
open ExactBoundedRouteRefutation

theorem no_extensional_reject_core (M : PolyDTMCandidate) :
    ¬ Nonempty (ExtensionalRejectCompilerCore M) := by
  rintro ⟨E⟩
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.fixed_point E.compile_computable
  have h := E.selfInput_ext c (E.compile c) hc.symm
  have hs := h.trans (E.compile_realizes c)
  exact no_rejectCircuit_same_input M (E.selfInput c) hs

theorem row1720_refuted : ¬ Nonempty UniformExtensionalRejectCompilerCore := by
  rintro ⟨U⟩
  exact no_extensional_reject_core P02LiteralFixedPointCountermodel.constantPairCandidate
    ⟨U.core P02LiteralFixedPointCountermodel.constantPairCandidate⟩

theorem row2694_refuted : ¬ UniformExtensionalRejectCompilerCoreGap :=
  row1720_refuted

#print axioms no_extensional_reject_core
#print axioms row1720_refuted
#print axioms row2694_refuted
end MCore.Real.ExactExtensionalRouteRefutation
