import MCore.Real.P01FixedVerifierDeterminization.RemainingPhysicalProducers
import MCore.Real.P01FixedVerifierDeterminization.FixedPhysicalRefinementSlice

namespace MCore.Real.P01FixedVerifierDeterminization
def row2806_exact : PhysicalMachineCore.FixedPhysicalVerifierRefinement where
  stateCount := row2577_exact.stateCount
  machine := row2577_exact.machine
  blank_none := row2577_exact.blank_none
  accepting := row2577_exact.accepting
  timeBound := row2577_exact.timeBound
  time_poly := row2577_exact.time_poly
  halts := row2577_exact.halts
  refines := row2577_exact.correct
#print axioms row2806_exact
end MCore.Real.P01FixedVerifierDeterminization
