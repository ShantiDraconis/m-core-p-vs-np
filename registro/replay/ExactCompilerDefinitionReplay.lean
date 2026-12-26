import Mathlib.Tactic
import MCore.Real.P02BoundedComputationEncoding
import MCore.Real.P02SelfInputHaltingBarrier
/- Isolated exact-definition replay. Does not import the full source modules
with identical names. Original definitions unchanged, proofs verified independently. -/
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace MCore.Real.P02CookLevinFromBoundedExec
open CanonicalFinalProof CanonicalCircuitBits P02BoundedComputationEncoding
def complementCandidate (M : PolyDTMCandidate) : PolyDTMCandidate where
  stateCount := M.stateCount
  machine := M.machine
  blank_none := M.blank_none
  accepting := fun q => !(M.accepting q)
  timeBound := M.timeBound
  time_poly := M.time_poly
def rejectCircuit
    (M : PolyDTMCandidate) (x : BitString) : CircuitK1.Circuit :=
  boundedExecCircuit (complementCandidate M) x (M.timeBound x.length)

end MCore.Real.P02CookLevinFromBoundedExec
namespace MCore.Real.P02EffectiveCompilerConstruction
open CanonicalFinalProof CanonicalCircuitBits P02BitStringNatCoding P02CodeSemanticInput P02CookLevinFromBoundedExec
def compilerValue
    (M : PolyDTMCandidate)
    (c : Nat.Partrec.Code) : Nat :=
  encodeBitsNat
    (encodeCircuit (rejectCircuit M (selfInput c)))
def UniformCompilerValueComputable : Prop :=
  ∀ M : PolyDTMCandidate, Computable (compilerValue M)

end MCore.Real.P02EffectiveCompilerConstruction
namespace MCore
namespace Real
namespace P02CompilerHaltingCounterexample

open CanonicalFinalProof
open CanonicalCircuitBits
open P02BitStringNatCoding
open P02CodeSemanticInput
open P02CookLevinFromBoundedExec
open P02EffectiveCompilerConstruction
open P02SelfInputHaltingBarrier

def barrierMachine : TM (Fin 1) (Option Bool) where
  initial := 0
  blank := none
  transition := fun q a => (q, a, .stay)
  halting := fun _ => true

def barrierCandidate : PolyDTMCandidate where
  stateCount := 0
  machine := barrierMachine
  blank_none := rfl
  accepting := fun _ => false
  timeBound := fun _ => 0
  time_poly := by
    refine ⟨0, 0, ?_⟩
    intro n
    simp

def barrierOutEmpty : Nat :=
  encodeBitsNat
    (encodeCircuit (rejectCircuit barrierCandidate []))

def barrierOutTrue : Nat :=
  encodeBitsNat
    (encodeCircuit (rejectCircuit barrierCandidate [true]))

theorem barrier_outputs_ne :
    barrierOutEmpty ≠ barrierOutTrue := by
  intro h
  have hb := encodeBitsNat_injective h
  have hl := congrArg List.length hb
  have hn : (encodeCircuit (rejectCircuit barrierCandidate [])).length ≠
      (encodeCircuit (rejectCircuit barrierCandidate [true])).length := by
    decide
  exact hn hl

theorem selfInput_markHalting_eq_empty_of_not_dom
    (c : Nat.Partrec.Code)
    (hdom : ¬(c.eval 0).Dom) :
    selfInput (markHalting c) = [] := by
  have hcNone : c.eval 0 = Part.none :=
    (Part.eq_none_iff').2 hdom
  have hmNone : (markHalting c).eval 0 = Part.none := by
    rw [markHalting_eval_zero, hcNone]
    rw [Part.bind_eq_bind, Part.bind_none]
  have hmNotDom : ¬((markHalting c).eval 0).Dom := by
    rw [hmNone]
    exact Part.not_none_dom
  unfold selfInput
  rw [dif_neg hmNotDom]

theorem compilerValue_markHalting_eq_true_iff
    (c : Nat.Partrec.Code) :
    compilerValue barrierCandidate (markHalting c) =
        barrierOutTrue ↔
      (c.eval 0).Dom := by
  constructor
  · intro hout
    by_contra hdom
    have hs :=
      selfInput_markHalting_eq_empty_of_not_dom c hdom
    have hEmpty :
        compilerValue barrierCandidate (markHalting c) =
          barrierOutEmpty := by
      simp [compilerValue, barrierOutEmpty, hs]
    exact barrier_outputs_ne (hEmpty.symm.trans hout)
  · intro hdom
    have hs :
        selfInput (markHalting c) = [true] :=
      (selfInput_markHalting_iff c).2 hdom
    simp [compilerValue, barrierOutTrue, hs]

/-- The concrete terminal compiler value is not computable for barrierCandidate:
otherwise equality with barrierOutTrue decides whether c.eval 0 halts. -/
theorem barrier_compilerValue_not_computable :
    ¬ Computable (compilerValue barrierCandidate) := by
  intro hComp
  have hMarked :
      Computable (fun c : Nat.Partrec.Code =>
        compilerValue barrierCandidate (markHalting c)) :=
    hComp.comp markHalting_computable
  have hEqDec :
      Computable (fun c : Nat.Partrec.Code =>
        decide
          (compilerValue barrierCandidate (markHalting c) =
            barrierOutTrue)) := by
    exact
      Primrec.eq.to_comp.comp hMarked
        (Computable.const barrierOutTrue)
  have hPred :
      ComputablePred (fun c : Nat.Partrec.Code =>
        compilerValue barrierCandidate (markHalting c) =
          barrierOutTrue) :=
    ⟨inferInstance, hEqDec⟩
  have hHalting :
      ComputablePred (fun c : Nat.Partrec.Code =>
        (c.eval 0).Dom) :=
    hPred.of_eq compilerValue_markHalting_eq_true_iff
  exact (ComputablePred.halting_problem 0) hHalting

/-- Falsification of the proposed terminal producer. -/
theorem uniformCompilerValueComputable_false :
    ¬ UniformCompilerValueComputable := by
  intro h
  exact barrier_compilerValue_not_computable (h barrierCandidate)

#print axioms MCore.Real.P02CompilerHaltingCounterexample.barrier_outputs_ne
#print axioms MCore.Real.P02CompilerHaltingCounterexample.barrier_compilerValue_not_computable
#print axioms MCore.Real.P02CompilerHaltingCounterexample.uniformCompilerValueComputable_false

end P02CompilerHaltingCounterexample
end Real
end MCore

namespace MCore.Real.P02KleeneBridge
open CanonicalFinalProof
structure EffectiveDiagonalCompiler (M : PolyDTMCandidate) where
  f : Nat.Partrec.Code → ℕ →. ℕ
  partrec : Partrec₂ f
end MCore.Real.P02KleeneBridge

namespace MCore.Real.P02ExactCompilerSemantics
open CanonicalFinalProof CanonicalCircuitBits P02KleeneBridge P02BitStringNatCoding P02CodeSemanticInput P02CookLevinFromBoundedExec
def CompilerSemantics
    (M : PolyDTMCandidate)
    (K : EffectiveDiagonalCompiler M) : Prop :=
  ∀ c : Nat.Partrec.Code,
    encodeBitsNat
      (encodeCircuit (rejectCircuit M (selfInput c))) ∈
        K.f c 0
def UniformExactCompilerSemantics : Prop :=
  ∀ M : PolyDTMCandidate,
    ∃ K : EffectiveDiagonalCompiler M,
      CompilerSemantics M K
end MCore.Real.P02ExactCompilerSemantics

namespace MCore.Real.P02EffectiveCompilerConstruction
open CanonicalFinalProof CanonicalCircuitBits P02KleeneBridge P02ExactCompilerSemantics P02BitStringNatCoding P02CodeSemanticInput P02CookLevinFromBoundedExec
theorem exact_implies_compilerValueComputable
    (M : PolyDTMCandidate)
    (K : EffectiveDiagonalCompiler M)
    (hSem : CompilerSemantics M K) :
    Computable (compilerValue M) := by
  have hAtZero :
      Partrec (fun c : Nat.Partrec.Code => K.f c 0) := by
    exact K.partrec.comp
      Computable.id
      (Computable.const 0)
  have hEq :
      (fun c : Nat.Partrec.Code => K.f c 0) =
        (fun c : Nat.Partrec.Code => Part.some (compilerValue M c)) := by
    funext c
    apply (Part.eq_some_iff).2
    simpa [CompilerSemantics, compilerValue] using hSem c
  rw [hEq] at hAtZero
  change Partrec (fun c : Nat.Partrec.Code =>
    Part.some (compilerValue M c))
  exact hAtZero
theorem uniformExactCompilerSemantics_refuted : ¬ UniformExactCompilerSemantics := by
  intro h
  apply P02CompilerHaltingCounterexample.uniformCompilerValueComputable_false
  intro M
  rcases h M with ⟨K,hSem⟩
  exact exact_implies_compilerValueComputable M K hSem
#print axioms uniformExactCompilerSemantics_refuted
end MCore.Real.P02EffectiveCompilerConstruction
