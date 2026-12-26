import MCore.Real.P02BoundedOpenMath
import MCore.Real.BoundedLengthFirewall
import MCore.Real.P02LiteralFixedPointCountermodel

namespace MCore.Real.ExactBoundedRouteRefutation
open CanonicalFinalProof CanonicalCircuitBits
open P02BoundedComputationEncoding P02CookLevinFromBoundedExec
open P02BoundedSemanticInput P02BoundedFinalBridge P02BoundedOpenMath
open BoundedLengthFirewall

theorem rejectCircuit_strict_growth (M : PolyDTMCandidate) (x : BitString) :
    x.length < (encodeCircuit (rejectCircuit M x)).length :=
  boundedExecBits_strict_growth (complementCandidate M) x (M.timeBound x.length)

theorem no_rejectCircuit_same_input (M : PolyDTMCandidate) (x : BitString) :
    x ≠ encodeCircuit (rejectCircuit M x) := by
  intro h
  exact (Nat.ne_of_lt (rejectCircuit_strict_growth M x)) (congrArg List.length h)

theorem no_bounded_same_input_at (M : PolyDTMCandidate) :
    ¬ BoundedSameInputAt M := by
  rintro ⟨fuel, code, h⟩
  exact no_rejectCircuit_same_input M (selfInputFuel fuel code) h

theorem no_bounded_same_input_witness (M : PolyDTMCandidate) :
    ¬ Nonempty (BoundedSameInputWitness M) :=
  fun h => no_bounded_same_input_at M ((boundedSameInputAt_iff M).2 h)

theorem row1553_refuted :
    ¬ OPEN_MATH_BOUNDED_SAME_INPUT := by
  intro h
  exact no_bounded_same_input_at P02LiteralFixedPointCountermodel.constantPairCandidate
    (h P02LiteralFixedPointCountermodel.constantPairCandidate)

#print axioms rejectCircuit_strict_growth
#print axioms no_rejectCircuit_same_input
#print axioms no_bounded_same_input_at
#print axioms no_bounded_same_input_witness
#print axioms row1553_refuted
end MCore.Real.ExactBoundedRouteRefutation
