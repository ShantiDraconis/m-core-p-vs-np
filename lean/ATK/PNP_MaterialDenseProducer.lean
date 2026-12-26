import ATK.PNP_MaterialDense
import MCore.Real.P01FixedVerifierDeterminization.MaterialAdapterProducer
namespace ATK.PNP
theorem row1183_exact : Material :=
  MCore.Real.P01FixedVerifierDeterminization.row1654_exact
theorem row1183_consumer : MCore.Real.CanonicalSATNTMAttack.CanonicalSATMachineClosure :=
  machine_of_material row1183_exact
#print axioms row1183_exact
#print axioms row1183_consumer
end ATK.PNP
