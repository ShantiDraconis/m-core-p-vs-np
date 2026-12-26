import MCore.Real.P01FixedVerifierDeterminization.T1DProducer
import MCore.Real.FinalProofEvidencePromotion

namespace MCore.Real.P01FixedVerifierDeterminization
open FinalProofEvidencePromotion
noncomputable def row1722_exact : P01EvidencePromotion where
  evidence := {
    evidenceId := "P01-RawTotalization-8e72bc6"
    lane := .p01Physical
    status := .greenSource
    claim := "Actual fixed finite-control NTM construction of canonical SAT in NP"
    exactScope := "Canonical encoded-bit length model only; no lower bound"
    sourceRepository := "ShantiDraconis/m-core-p-vs-np"
    sourceSha := "8e72bc6e03300380d287b009909d3f7dcd3abe71"
    sourcePath := "lean/MCore/Real/P01RawTotalizationProducer.lean"
    workflowRun := none
    notes := "Kernel replay Lean 4.19; verified 157-module archive; raw producer source blob 3def7199613ba95598749139ea1e6ce3ed4d6d1b"
  }
  construction := row2689_exact.integrated
#print axioms row1722_exact
end MCore.Real.P01FixedVerifierDeterminization
