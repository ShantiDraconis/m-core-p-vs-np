import MCore.Real.P01PreservingUnaryTruncationLaw
import MCore.Real.P01PreservingUnaryReaderMaterial
import Mathlib.Data.List.Dedup

namespace MCore.Real.ReaderTruncationRecovery
open CanonicalFinalProof
open P01PreservingUnaryTruncationLaw
open P01PreservingUnaryWitnessMachine
open P01PreservingUnaryReaderMaterial

def initial : ReaderSearchState :=
  initialSearchState [true] 0 (by decide)

def atStep (k : Nat) : ReaderSearchState :=
  { initial with config := preservingUnaryReadMachine.run k initial.config }

def reachable (s : ReaderSearchState) : Prop :=
  ∃ k : Nat, k < 6 ∧ s = atStep k

def blocking (s : ReaderSearchState) : Prop :=
  reachable s ∧ s.config.state = .reject

def remaining (s : ReaderSearchState) : Nat :=
  match s.config.state with
  | .index0 => 5
  | .finalZeroSep => 4
  | .finalZeroRead => 3
  | .finalZeroBackTrue => 2
  | .finalZeroTermTrue => 1
  | _ => 0

def descendingEdge (a b : ReaderSearchState) : Prop :=
  reachable a ∧ reachable b ∧
  b.config = preservingUnaryReadMachine.step a.config ∧
  remaining b < remaining a

noncomputable def space : CompleteSearchSpace reachable := by
  classical
  refine {
    states := ((List.range 6).map atStep).dedup
    nodup := List.nodup_dedup _
    complete := ?_
  }
  rintro s ⟨k,hk,rfl⟩
  exact List.mem_dedup.mpr (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩)

theorem trace_never_rejects : ∀ s, ¬ blocking s := by
  rintro s ⟨⟨k,hk,rfl⟩,hr⟩
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases h with h|h|h|h|h|h <;> subst k <;> contradiction

def descent : LoopMeasure descendingEdge :=
  ⟨remaining, fun h => h.2.2.2⟩

/-- The search uses one actual zero-index run; universal closure is independently
proved for every witness and valid index by the recovered physical producer. -/
noncomputable def recoveredLaw : TruncationLaw reachable blocking descendingEdge := by
  classical
  exact {
    blockingDecidable := Classical.decPred blocking
    completeSpace := space
    loopMeasure := descent
    runSearch := .exhausted ⟨trace_never_rejects⟩
  }

noncomputable def closureProducers : SearchClosureProducers (IsBlocking := blocking) recoveredLaw.loopMeasure :=
  { found := fun _ => ConcreteClosureWitnessPreservingUnary
    exhausted := fun _ => ConcreteClosureWitnessPreservingUnary
    loopDetected := fun _ => ConcreteClosureWitnessPreservingUnary }

theorem row2768_corrected : ExactTruncationClosureProducer :=
  ⟨reachable, blocking, descendingEdge, recoveredLaw, ⟨closureProducers⟩⟩

theorem row2768_corrected_consumer :
    P01PreservingUnaryReaderCertificate.PreservingUnaryReaderGap :=
  exact_truncation_closure_producer_closes row2768_corrected

#print axioms row2768_corrected
#print axioms row2768_corrected_consumer
#print axioms trace_never_rejects
end MCore.Real.ReaderTruncationRecovery
