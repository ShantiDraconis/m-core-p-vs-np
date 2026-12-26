import MCore.Real.P01FixedVerifierDeterminization.PhysicalVerifierProducer
import MCore.Real.P01PhysicalRealizationAssembly
import MCore.Real.P01FastPathAttack

namespace MCore.Real.P01FixedVerifierDeterminization
def row2804_exact : P01PhysicalRealizationAssembly.PhysicalMachineCore where
  stateCount := row2577_exact.stateCount
  machine := row2577_exact.machine
  blank_none := row2577_exact.blank_none
  accepting := row2577_exact.accepting
  timeBound := row2577_exact.timeBound
  time_poly := row2577_exact.time_poly
  halts := row2577_exact.halts
  correct := row2577_exact.correct

theorem row2818_exact : P01FastPathAttack.P01PhysicalVerifierTarget := ⟨row2805_exact⟩
#print axioms row2804_exact
#print axioms row2818_exact
end MCore.Real.P01FixedVerifierDeterminization
