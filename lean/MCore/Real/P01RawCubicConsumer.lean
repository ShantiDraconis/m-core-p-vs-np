import MCore.Real.P01VerifierPhaseMinCut
import MCore.Real.P01RawCubicTotalizationProducer

namespace MCore.Real.P01RawCubicConsumer

theorem row2764_exact : P01VerifierPhaseMinCut.RawSourceClosure :=
  P01RawCubicTotalizationProducer.decodeCircuit_none_fail_closed_raw

theorem row2764_consumer : P01FinalCertificate.P01ConstructionGap :=
  P01VerifierPhaseMinCut.p01ConstructionGap_of_rawSourceClosure row2764_exact

#print axioms row2764_exact
#print axioms row2764_consumer
end MCore.Real.P01RawCubicConsumer
