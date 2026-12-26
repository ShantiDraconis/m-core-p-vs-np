import MCore.Real.P02CookLevinSemanticSizeProducer
import MCore.Real.P01RawGlobalBudgetLift

namespace MCore.Real.P02CookLevinPolynomialClock

open CanonicalFinalProof CanonicalSATBoundary CanonicalCircuitBits
open P02EqualityBranchMaterialFrontier PNPNTMTableauEncoding

/-- Arbitrary candidate.timeBound is only propositionally bounded and need
not be computable. Choose fixed coefficients once per realization and
use the explicit monomial clock, preserving acceptance after early halt. -/
def monomialSemantic {L : BitLanguage} (R : PolyNTMRealization L)
    (c e : Nat)
    (hclock : ∀ n, R.candidate.timeBound n ≤ c*(n+1)^e) :
    SemanticReduction R where
  reduce x := encodeCircuit (boundedExecCircuit_NTM R.candidate x
    (c*(x.length+1)^e))
  correct := by
    intro x
    change L x ↔ SATBits circuitBitEncoding (encodeCircuit
      (boundedExecCircuit_NTM R.candidate x (c*(x.length+1)^e)))
    rw [encoded_sat_equivalence,tableau_correctness_iff]
    have h := R.decides x
    exact h.2.symm.trans (P01RawGlobalBudgetLift.acceptsWithin_iff_after_halt
      R.candidate.machine (R.candidate.timeBound x.length)
      (c*(x.length+1)^e) (initialNTMConfig R.candidate.machine x) (hclock x.length) h.1).symm

def monomialSize {L : BitLanguage} (R : PolyNTMRealization L)
    (c e : Nat)
    (hclock : ∀ n, R.candidate.timeBound n ≤ c*(n+1)^e) :
    ReductionSizePolynomial (monomialSemantic R c e hclock) := by
  refine ⟨tableauEncodingCoeff R.candidate*(c+1)^4,(e+1)*4,?_⟩
  intro x
  let n := x.length
  let t := c*(n+1)^e
  have hp : 1 ≤ (n+1)^e := Nat.pow_pos (by omega)
  have hn : n+1 ≤ (n+1)^(e+1) := by
    rw [Nat.pow_succ]
    exact Nat.le_mul_of_pos_left _ hp
  have ht : t ≤ c*(n+1)^(e+1) :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by omega) (by omega))
  have hr : n+t+1 ≤ (c+1)*(n+1)^(e+1) := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have hpow := Nat.pow_le_pow_left hr 4
  have hh := Nat.mul_le_mul_left (tableauEncodingCoeff R.candidate) hpow
  have henc := boundedExec_encoded_length_poly R.candidate x t
  exact Nat.le_trans henc (by simpa [Nat.mul_pow,Nat.pow_mul,Nat.mul_assoc,n,t] using hh)

/-- For the exact original certificate type, the remaining field is now an
ordinary physical program with an explicit polynomial input clock, rather than
an arbitrary (possibly noncomputable) declared timeBound function. -/
theorem monomial_material_of_physical {L : BitLanguage} (R : PolyNTMRealization L)
    (c e : Nat)
    (hclock : ∀ n, R.candidate.timeBound n ≤ c*(n+1)^e)
    (P : ReductionComputationCertificate (monomialSemantic R c e hclock)) :
    Nonempty (CookLevinMaterial R) :=
  ⟨⟨monomialSemantic R c e hclock,monomialSize R c e hclock,P⟩⟩

#print axioms monomialSemantic
#print axioms monomialSize
#print axioms monomial_material_of_physical
end MCore.Real.P02CookLevinPolynomialClock
