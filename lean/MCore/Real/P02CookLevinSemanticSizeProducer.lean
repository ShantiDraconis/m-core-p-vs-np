import MCore.Real.P02EqualityBranchMaterialFrontier
import MCore.Real.PNPNTMTableauEncoding

namespace MCore.Real.P02CookLevinSemanticSizeProducer
open CanonicalFinalProof CanonicalSATBoundary CanonicalCircuitBits
open P02EqualityBranchMaterialFrontier PNPNTMTableauEncoding

/-- Historical tableau correctness supplies the actual semantic field of the
universal materializer. This is not a physical computation certificate. -/
def semanticProducer {L : BitLanguage} (R : PolyNTMRealization L) :
    SemanticReduction R where
  reduce x := encodeCircuit (boundedExecCircuit_NTM
    R.candidate x (R.candidate.timeBound x.length))
  correct := by
    intro x
    change L x ↔ SATBits circuitBitEncoding
      (encodeCircuit (boundedExecCircuit_NTM R.candidate x (R.candidate.timeBound x.length)))
    rw [encoded_sat_equivalence, tableau_correctness_iff]
    exact (R.decides x).2.symm

/-- Arbitrary clock exponent is handled uniformly, not by an empirical test.
The extracted coefficient and exponent are fixed once per input realization. -/
noncomputable def sizeProducer {L : BitLanguage} (R : PolyNTMRealization L) :
    ReductionSizePolynomial (semanticProducer R) := by
  let c := Classical.choose R.candidate.time_poly
  let e := Classical.choose (Classical.choose_spec R.candidate.time_poly)
  have h : ∀ n, R.candidate.timeBound n ≤ c*(n+1)^e :=
    Classical.choose_spec (Classical.choose_spec R.candidate.time_poly)
  refine ⟨tableauEncodingCoeff R.candidate*(c+1)^4, (e+1)*4, ?_⟩
  intro x
  let n := x.length
  let t := R.candidate.timeBound n
  have hn : n+1 ≤ (n+1)^(e+1) := by
    have hp : 1 ≤ (n+1)^e := Nat.pow_pos (by omega)
    rw [Nat.pow_succ]
    exact Nat.le_mul_of_pos_left _ hp
  have ht : t ≤ c*(n+1)^(e+1) :=
    Nat.le_trans (h n) (Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr : n+t+1 ≤ (c+1)*(n+1)^(e+1) := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have hpow := Nat.pow_le_pow_left hr 4
  have hh := Nat.mul_le_mul_left (tableauEncodingCoeff R.candidate) hpow
  have henc := boundedExec_encoded_length_poly R.candidate x t
  exact Nat.le_trans henc (by simpa [Nat.mul_pow,Nat.pow_mul,Nat.mul_assoc,n,t] using hh)

#print axioms semanticProducer
#print axioms sizeProducer

end MCore.Real.P02CookLevinSemanticSizeProducer
