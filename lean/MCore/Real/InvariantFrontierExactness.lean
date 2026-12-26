import MCore.Real.P02SemanticNegationCounterexample
import MCore.Real.PNPMaterialInhabitant

namespace MCore.Real.InvariantFrontierExactness
open CanonicalFinalProof CanonicalCircuitBits CanonicalSATBoundary
open P02TotalCandidateFailureMinCut P02SemanticInvariantCore
open P02SemanticNegationReduction P02SemanticNegationCounterexample

/-- Exact pointwise obstruction: on the two-constant reduction, an invariant
exists precisely when the candidate misclassifies at least one constant. -/
theorem invariant_iff_constant_error
    (M : PolyDTMCandidate) (hTotal : DeclaredClockTotal M) :
    SemanticNegationInvariantPoint M hTotal ↔
      (DeclaredAccepts M (encodeCircuit (.const false)) ∨
       ¬ DeclaredAccepts M (encodeCircuit (.const true))) := by
  constructor
  · rintro ⟨w⟩
    have hw := w.invariant
    change DeclaredAccepts M (semanticNegationBits M w.source) ↔
      DeclaredAccepts M w.source at hw
    by_cases hx : DeclaredAccepts M w.source
    · left
      have hb := (declaredAcceptBit_true_iff M w.source).2 hx
      simpa [semanticNegationBits, semanticNegationCircuit, hb] using hw.mpr hx
    · right
      have hb : declaredAcceptBit M w.source = false := by
        cases h : declaredAcceptBit M w.source
        · rfl
        · exact False.elim (hx ((declaredAcceptBit_true_iff M w.source).1 h))
      intro ht
      apply hx
      apply hw.mp
      simpa [semanticNegationBits, semanticNegationCircuit, hb] using ht
  · rintro (hf | ht)
    · refine ⟨{ source := encodeCircuit (.const false), invariant := ?_ }⟩
      change DeclaredAccepts M (semanticNegationBits M (encodeCircuit (.const false))) ↔
        DeclaredAccepts M (encodeCircuit (.const false))
      have hb := (declaredAcceptBit_true_iff M _).2 hf
      simp [semanticNegationBits, semanticNegationCircuit, hb]
    · refine ⟨{ source := encodeCircuit (.const true), invariant := ?_ }⟩
      change DeclaredAccepts M (semanticNegationBits M (encodeCircuit (.const true))) ↔
        DeclaredAccepts M (encodeCircuit (.const true))
      have hb : declaredAcceptBit M (encodeCircuit (.const true)) = false := by
        cases h : declaredAcceptBit M (encodeCircuit (.const true))
        · rfl
        · exact False.elim (ht ((declaredAcceptBit_true_iff M _).1 h))
      simp [semanticNegationBits, semanticNegationCircuit, hb]

/-- Refutation of the actual universal premise in registry row 2090. -/
theorem row2090_refuted : ¬ SEMANTIC_NEGATION_INVARIANT_OPEN_MATH := by
  intro H
  rcases (invariant_iff_constant_error secondBitCandidate secondBitCandidate_total).mp
    (H secondBitCandidate secondBitCandidate_total) with hf | ht
  · exact secondBit_rejects_constFalse hf
  · exact ht secondBit_accepts_constTrue

/-- A semantic disagreement at y lets a complement reduction be patched only
at y. The resulting reduction preserves the answer at that very seed. -/
noncomputable def patchedReduction
    (M : PolyDTMCandidate) (hTotal : DeclaredClockTotal M)
    (y : BitString) (hy : ¬ (DeclaredAccepts M y ↔ P02SemanticNegationReduction.CanonicalSAT y)) :
    ComplementSemanticReduction M hTotal := by
  classical
  refine { reduce := fun x => if x = y then y else semanticNegationBits M x, correct := ?_ }
  intro x
  by_cases h : x = y
  · subst x
    simp only [if_pos rfl]
    by_cases ha : DeclaredAccepts M y <;>
      by_cases hs : P02SemanticNegationReduction.CanonicalSAT y <;> simp_all
  · simp only [if_neg h]
    exact semanticNegationBits_flip M x

/-- Arbitrary complement-reduction invariants encode the actual lower bound,
unlike the refuted two-constant specialization. This is equivalence, not a
proof of either open side. -/
theorem row2093_iff_universalFailure :
    TOTAL_INVARIANT_POINT_OPEN_MATH ↔
      UniversalFailure P02SemanticNegationReduction.CanonicalSAT := by
  constructor
  · exact totalInvariantPoint_closes_G2
  · intro h
    classical
    let P := totalSemanticFailureProducer_of_universalFailure h
    let R : ∀ (M : PolyDTMCandidate) (ht : DeclaredClockTotal M),
        ComplementSemanticReduction M ht :=
      fun M ht => patchedReduction M ht (P.counterexample M ht) (P.disagrees M ht)
    refine ⟨R, ?_⟩
    intro M ht
    refine ⟨{source := P.counterexample M ht, invariant := ?_}⟩
    change DeclaredAccepts M ((R M ht).reduce (P.counterexample M ht)) ↔
      DeclaredAccepts M (P.counterexample M ht)
    simp [R, patchedReduction]

/-- Exact transport to the already registered SAT lower-bound root 661. -/
theorem row2093_iff_row661 :
    TOTAL_INVARIANT_POINT_OPEN_MATH ↔
      ¬ InP PNPMaterialInhabitant.CanonicalSATBits := by
  constructor
  · intro h
    exact universal_failure_implies_not_in_p (row2093_iff_universalFailure.mp h)
  · intro h
    exact row2093_iff_universalFailure.mpr (not_in_p_implies_universal_failure h)

#print axioms row2093_iff_row661
#print axioms invariant_iff_constant_error
#print axioms row2090_refuted
#print axioms patchedReduction
#print axioms row2093_iff_universalFailure
end MCore.Real.InvariantFrontierExactness
