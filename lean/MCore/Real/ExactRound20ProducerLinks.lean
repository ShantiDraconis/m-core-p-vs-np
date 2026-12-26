import MCore.Real.P02ReducedProducerFalsification
import MCore.Real.P02UniversalWitnessChain

namespace MCore.Real.ExactRound20ProducerLinks
open CanonicalFinalProof P02FinalProofProducer P02ReducedProducerFalsification
open P02DiagonalFrontier P02WitnessChain P02G21G22Attack P02TerminalFrontier

/-- Exact original branch has no inhabitant. Do not mistake this for P = NP. -/
theorem row2530_refuted : ¬ Nonempty ReducedProducer :=
  not_ReducedProducer

/-- The original consumer's domain is empty, independently of its conclusion. -/
theorem row2530_consumer_domain_empty (r : ReducedProducer) : False :=
  row2530_refuted ⟨r⟩

/-- A single actual diagonal family discharges the two historical consumers
after an independently supplied witness. This is a conditional composition. -/
theorem diagonal_gap_fanout (h : DiagonalFixedPointGap) :
    P02Target ∧ UniversalWitnessExists ∧ G21Pointwise :=
  ⟨diagonal_fixed_point_gap_closes_p02 h,
    diagonalFixedPointGap_to_universalWitnessExists h,
    universalWitnessExists_to_g21Pointwise
      (diagonalFixedPointGap_to_universalWitnessExists h)⟩

/-- Pointwise failure and target are equivalent; this does not construct either. -/
theorem witness_p02_g21_equiv :
    (UniversalWitnessExists ↔ P02Target) ∧
      (P02Target ↔ G21Pointwise) :=
  ⟨universalWitnessExists_iff_p02Target, g21_pointwise_iff_p02_target.symm⟩

/-- The two pointwise/contradiction consumers have the same truth condition. -/
theorem g21_g22_equiv : G21Pointwise ↔ G22Contradiction :=
  ⟨g21_implies_g22, g22_implies_g21⟩

#print axioms row2530_refuted
#print axioms row2530_consumer_domain_empty
#print axioms diagonal_gap_fanout
#print axioms witness_p02_g21_equiv
#print axioms g21_g22_equiv
end MCore.Real.ExactRound20ProducerLinks
