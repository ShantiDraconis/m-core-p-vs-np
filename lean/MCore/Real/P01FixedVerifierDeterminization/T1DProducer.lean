import MCore.Real.P01FixedVerifierDeterminization.PhysicalVerifierProducer
import MCore.Real.P01T1DClosureContract
import MCore.Real.P01RawTotalizationProducer

namespace MCore.Real.P01FixedVerifierDeterminization
open CanonicalFinalProof P01T1DClosureContract P01IntegratedNTMRequirements
open P01WitnessPrepGlobal P01WitnessPreservingPrep P01FinalCertificate

def witnessPrep_exact : WitnessPrepExecutionCertificate where
  halts := prepPhase.halts
  reached_layout := by
    intro bs z hz
    obtain ⟨w, _, h⟩ := (prep_run_T bs z).mp hz
    exact ⟨w, congrArg Configuration.tape h⟩

noncomputable def row2689_exact : T1DImplementationPackage where
  witnessPrep := witnessPrep_exact
  fullVerifier := row2577_exact
  integrated := Classical.choice P01RawTotalizationProducer.p01ConstructionGap_closed

theorem row2690_exact : T1DImplementationGap := ⟨row2689_exact⟩

#print axioms witnessPrep_exact
#print axioms row2689_exact
#print axioms row2690_exact
end MCore.Real.P01FixedVerifierDeterminization
