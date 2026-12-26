import MCore.Real.P01PhysicalRealizationAssembly
namespace MCore.Real.PhysicalMachineCore
open CanonicalFinalProof CanonicalCircuitBits CanonicalSATWitness CanonicalSATVerifier P01PhysicalRealizationAssembly
structure FixedPhysicalVerifierRefinement where
  stateCount : Nat
  machine : TM (Fin (stateCount + 1)) (Option Bool)
  blank_none : machine.blank = none
  accepting : Fin (stateCount + 1) → Bool
  timeBound : TimeBound
  time_poly : PolynomialTimeBound timeBound
  halts :
    ∀ (phi : CircuitK1.Circuit) (w : SATWitness phi),
      machine.HaltsWithin
        (timeBound (encodeCircuit phi).length)
        { state := machine.initial,
          tape := P01FullVerifierMachine.verifierInputTape
            (witnessBits w) (encodeCircuit phi) }
  refines :
    ∀ (phi : CircuitK1.Circuit) (w : SATWitness phi),
      accepting
        (machine.run
          (timeBound (encodeCircuit phi).length)
          { state := machine.initial,
            tape := P01FullVerifierMachine.verifierInputTape
              (witnessBits w) (encodeCircuit phi) }).state = true ↔
        verifyWitness phi w = true

def FixedPhysicalVerifierRefinement.toPhysicalMachineCore
    (R : FixedPhysicalVerifierRefinement) :
    P01PhysicalRealizationAssembly.PhysicalMachineCore where
  stateCount := R.stateCount
  machine := R.machine
  blank_none := R.blank_none
  accepting := R.accepting
  timeBound := R.timeBound
  time_poly := R.time_poly
  halts := R.halts
  correct := R.refines

def FixedPhysicalVerifierRefinement.toRealization
    (R : FixedPhysicalVerifierRefinement) :
    P01FullVerifierPhysical.PhysicalVerifierRealization :=
  R.toPhysicalMachineCore.toRealization

theorem fixed_refinement_closes_physicalVerifierGap
    (R : FixedPhysicalVerifierRefinement) :
    P01FullVerifierPhysical.PhysicalVerifierGap := by
  exact ⟨R.toRealization⟩


#print axioms fixed_refinement_closes_physicalVerifierGap
end MCore.Real.PhysicalMachineCore
