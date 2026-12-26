import MCore.Real.ASTClockLowerBound
import MCore.Real.P01RawTotalizationProducer

namespace MCore.Real.ASTClock
open FinalExternalCanonical CanonicalSATNTMAttack
/-- Historical endpoint inhabited using a genuine archived physical P01
producer and the exact AST-size lower bound. This is not standard P vs NP:
the deterministic side charges AST nodes, while the NP side charges encoded
bit length. -/
theorem row1750_exact : FINAL_EXTERNAL := by
  exact ⟨P01FinalCertificate.construction_closes_p01
    P01RawTotalizationProducer.p01ConstructionGap_closed,
    ⟨row775_exact⟩⟩

theorem historical_root_exact : FINAL_ROOT :=
  final_external_to_root row1750_exact

#print axioms P01RawTotalizationProducer.p01ConstructionGap_closed
#print axioms row1750_exact
#print axioms historical_root_exact
end MCore.Real.ASTClock
