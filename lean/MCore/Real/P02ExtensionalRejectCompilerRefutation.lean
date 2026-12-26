import MCore.Real.P02ExtensionalCoreAfterCookLevin
import MCore.Real.P02BoundedOpenMathRefutation

namespace MCore.Real.P02ExtensionalRejectCompilerRefutation
open CanonicalFinalProof CanonicalCircuitBits P02ExtensionalCoreAfterCookLevin
open P02BoundedOpenMathRefutation P02CookLevinFromBoundedExec

/-- Extensional fixed points do not cure literal tableau expansion: a
semantics-invariant carrier with the asserted exact output would have to
be identical to a strictly longer string. -/
theorem no_extensionalRejectCore (M : PolyDTMCandidate) :
    ¬ Nonempty (ExtensionalRejectCompilerCore M) := by
  rintro ⟨E⟩
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.fixed_point E.compile_computable
  have he := E.selfInput_ext c (E.compile c) hc.symm
  have hr := E.compile_realizes c
  have hfixed : E.selfInput c = encodeCircuit (rejectCircuit M (E.selfInput c)) := he.trans hr
  have hlen := rejectCircuit_strictly_expands M (E.selfInput c)
  rw [← hfixed] at hlen
  exact Nat.lt_irrefl _ hlen

theorem row1720_refuted : ¬ Nonempty UniformExtensionalRejectCompilerCore := by
  rintro ⟨U⟩
  exact no_extensionalRejectCore zeroCandidate ⟨U.core zeroCandidate⟩

theorem row2694_refuted : ¬ UniformExtensionalRejectCompilerCoreGap :=
  row1720_refuted

#print axioms no_extensionalRejectCore
#print axioms row1720_refuted
#print axioms row2694_refuted
end MCore.Real.P02ExtensionalRejectCompilerRefutation
