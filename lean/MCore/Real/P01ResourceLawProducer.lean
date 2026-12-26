import MCore.Real.OpenMathCore.Asymptotic
import MCore.Real.P01PhysicalTapeSpace

namespace MCore.Real.P01ResourceLawProducer

open CanonicalFinalProof P01PolynomialBudgetAlgebra OpenMathCore
open P01PhysicalTapeSpace P01ExactVerifierGlobalBudget

/-- A real instance of the exact historical resource law: time from the
certified raw verifier and space from its actual physical tape bound. -/
def row1721_exact : PolynomialResourceLaw where
  time := checkedVerifierExactTimeBound
  space := verifierSpaceBound
  time_degree := ⟨3,8192,fun _ => Nat.le_refl _⟩
  space_degree := by
    rcases verifier_space_poly with ⟨c,e,h⟩
    exact ⟨e,c,h⟩

theorem row1721_consumer : PolynomialTimeBound row1721_exact.time :=
  resourceLaw_time_poly row1721_exact

theorem row1721_space_consumer : PolynomialTimeBound row1721_exact.space :=
  resourceLaw_space_poly row1721_exact

#print axioms row1721_exact
#print axioms row1721_consumer
#print axioms row1721_space_consumer

end MCore.Real.P01ResourceLawProducer
