import MCore.Real.P01RawTotalizationProducer

namespace MCore.Real.PNPDiscovery
open P01FinalCertificate

/-- The literal original definition from BarrierPressure.lean.
Its historical source blob is 4ee5eb8933047a27550f617ad7a8ee19501f5c5d. -/
def SATInNPPhysicalGap : Prop :=
  Nonempty P01MachineConstruction

/-- Shape of the historical ledger. Other four propositions are parameters
of the constructor, not hypotheses or proof terms in this theorem. The
first projection is definitionally independent of their values. This
is a precise projection slice, not the full discovery ledger. -/
structure MaterialSATProjectionShape where
  materialSATInNP : Prop := SATInNPPhysicalGap
  materialSeparation : Prop
  layoutMechanical : Prop
  normalizedInfrastructure : Prop
  semanticSelfReferenceClosure : Prop

def materialSATProjectionShape
    (separation layout normalized semantic : Prop) : MaterialSATProjectionShape where
  materialSATInNP := SATInNPPhysicalGap
  materialSeparation := separation
  layoutMechanical := layout
  normalizedInfrastructure := normalized
  semanticSelfReferenceClosure := semantic

theorem material_projection_identity
    (separation layout normalized semantic : Prop) :
    (materialSATProjectionShape separation layout normalized semantic).materialSATInNP =
      SATInNPPhysicalGap := rfl

/-- Exact normalized target of historical exactOpenMathLedger.materialSATInNP.
The original record explicitly defaults first field to SATInNPPhysicalGap.
No separation/layout/normalized/semantic proposition is assumed or proved. -/
theorem row2072_exact_normal_form : SATInNPPhysicalGap :=
  P01RawTotalizationProducer.p01ConstructionGap_closed

theorem row2072_projection
    (separation layout normalized semantic : Prop) :
    (materialSATProjectionShape separation layout normalized semantic).materialSATInNP :=
  row2072_exact_normal_form

#print axioms material_projection_identity
#print axioms row2072_exact_normal_form
#print axioms row2072_projection
end MCore.Real.PNPDiscovery
