import MCore.Real.P01MaterialInhabitantFrontier
import MCore.Real.P01RawCubicRelabelTransfer

namespace MCore.Real.P01MaterialExactProducer

open CanonicalFinalProof P01MaterialInhabitantFrontier
open P01CheckedVerifierFiniteState P01MaterialGlobalBudget
open P01RawCubicConsumer P01ExactBoundedCircuitProducer
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem row1569_exact : VerifierMaterialCore where
  halts := by
    intro bs w hw
    exact (total_for_any_relabel checkedVerifierStateEncode checkedVerifierStateDecode
      checkedVerifierStateDecode_encode bs w hw).1
  correct := by
    intro bs w hw
    exact (total_for_any_relabel checkedVerifierStateEncode checkedVerifierStateDecode
      checkedVerifierStateDecode_encode bs w hw).2

theorem row1569_consumer : P01FinalCertificate.P01ConstructionGap :=
  p01_of_material_core row1569_exact

theorem binaryExactCore : BinaryExactCore where
  and_compose := by
    intro sigma witness mode left right hleft hright
    exact circuit_exact_bounded_certificate sigma witness (.and left right) mode
  or_compose := by
    intro sigma witness mode left right hleft hright
    exact circuit_exact_bounded_certificate sigma witness (.or left right) mode

#print axioms row1569_exact
#print axioms row1569_consumer
#print axioms binaryExactCore

end MCore.Real.P01MaterialExactProducer
