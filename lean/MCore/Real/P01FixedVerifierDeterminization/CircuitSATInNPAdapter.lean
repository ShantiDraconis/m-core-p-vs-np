import MCore.Real.P01FixedVerifierDeterminization.VariableCompression
import MCore.Real.P01FixedVerifierDeterminization.T1DProducer

namespace MCore.Real.CanonicalVariableCompression
open MCore.CircuitK1 CanonicalFinalProof CanonicalCircuitBits
open P01FinalCertificate

theorem compressed_length_succ_le (φ : Circuit) :
    (encodeCircuit (compress φ)).length + 1 ≤ 5 * (size φ + 1)^2 := by
  let n := size φ
  have h1 : n+4 ≤ 4*(n+1) := by omega
  have h2 := Nat.mul_le_mul h1 (show n ≤ n+1 by omega)
  have h3 : (n+4)*n ≤ 4*(n+1)^2 := by
    simpa [Nat.pow_two,Nat.mul_assoc] using h2
  have h4 := compressed_length φ
  change (encodeCircuit (compress φ)).length ≤ (n+4)*n at h4
  have hp : 1 ≤ (n+1)^2 := Nat.pow_pos (by omega)
  change (encodeCircuit (compress φ)).length + 1 ≤ 5*(n+1)^2
  omega

/-- Transport the real hardened bitstring verifier to the older Circuit
language without compiling the truth value into the tape. The encoder only
relabels the finitely occurring variables to their first occurrence indices. -/
noncomputable def oldCircuitRealization (C : P01MachineConstruction) :
    MCore.Real.PolyNTMRealization SATLanguage := by
  let c : Nat := Classical.choose C.time_poly
  let e : Nat := Classical.choose (Classical.choose_spec C.time_poly)
  have hpoly : ∀ n, C.timeBound n ≤ c*(n+1)^e :=
    Classical.choose_spec (Classical.choose_spec C.time_poly)
  let T : TimeBound := fun n => c*(5*(n+1)^2)^e
  refine {
    State := Fin (C.stateCount+1)
    Symbol := Option Bool
    machine := C.machine
    encode := fun φ => initialNTMConfig C.machine (encodeCircuit (compress φ))
    timeBound := T
    encode_initial := fun _ => rfl
    time_poly := ?_
    decides := ?_
  }
  · refine ⟨c*5^e,2*e,fun n => ?_⟩
    dsimp [T]
    rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_assoc]
    exact Nat.le_refl _
  · intro φ
    let bs := encodeCircuit (compress φ)
    let cfg := initialNTMConfig C.machine bs
    have hf : C.timeBound bs.length ≤ T (size φ) := by
      dsimp [T]
      exact Nat.le_trans (hpoly bs.length)
        (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (compressed_length_succ_le φ) e))
    have hh := C.halts bs
    refine ⟨P01NTMRunLaws.haltsWithin_mono_le _ _ _ _ hf hh,?_⟩
    exact (P01RawGlobalBudgetLift.acceptsWithin_iff_after_halt C.machine _ _ cfg hf hh).trans
      ((C.accepts_iff bs).trans
        ((encoded_sat_equivalence (compress φ)).trans (compress_sat φ)))

theorem row1375_exact : MCore.Real.SATInNP :=
  ⟨oldCircuitRealization P01FixedVerifierDeterminization.row2689_exact.integrated⟩

#print axioms compressed_length_succ_le
#print axioms oldCircuitRealization
#print axioms row1375_exact
end MCore.Real.CanonicalVariableCompression
