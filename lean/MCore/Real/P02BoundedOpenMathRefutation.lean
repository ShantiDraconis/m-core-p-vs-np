import MCore.Real.P02BoundedOpenMath

namespace MCore.Real.P02BoundedOpenMathRefutation
open CanonicalFinalProof CanonicalCircuitBits CircuitK1
open P02BoundedComputationEncoding P02CookLevinFromBoundedExec
open P02BoundedOpenMath P02BoundedSemanticInput

/-- Exact strict expansion of the historical DTM tableau (formerly certified
in the isolated AntiTableauRefutation). Now replayed on the full original source. -/
theorem cnf_clause_count_le_encoding_length (cs : CNF) :
    cs.length ≤ (encodeCircuit (cnfCircuit cs)).length := by
  induction cs with
  | nil => simp
  | cons a cs ih =>
      simp only [List.length_cons, cnfCircuit, encodeCircuit, List.length_append]
      omega

theorem left_cell_clause_count
    (M : PolyDTMCandidate) (x : BitString) (t : Nat) (l : List Nat) :
    l.length ≤ (l.flatMap (fun i =>
      setLeftCell [] M x t 0 i ((inputTape x).left.getD i M.machine.blank))).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h : (setLeftCell [] M x t 0 a
        ((inputTape x).left.getD a M.machine.blank)).length = 3 := by
          simp [setLeftCell, setSymbolClauses, alphabet]
      rw [h]
      omega

theorem initial_clause_count_gt_input (M : PolyDTMCandidate) (x : BitString) (t : Nat) :
    x.length < (initialCNF M x t).length := by
  have h := left_cell_clause_count M x t (List.range (radius x t))
  rw [List.length_range] at h
  unfold initialCNF
  simp only [List.length_append]
  unfold radius at h ⊢
  omega

theorem rejectCircuit_strictly_expands (M : PolyDTMCandidate) (x : BitString) :
    x.length < (encodeCircuit (rejectCircuit M x)).length := by
  let N := complementCandidate M
  let t := M.timeBound x.length
  have h := initial_clause_count_gt_input N x t
  have h2 : (initialCNF N x t).length ≤ (boundedExecTableauCNF N x t).length := by
    simp [boundedExecTableauCNF]
  have h3 := cnf_clause_count_le_encoding_length (boundedExecTableauCNF N x t)
  exact Nat.lt_of_lt_of_le h (Nat.le_trans h2 h3)

theorem no_boundedSameInputAt (M : PolyDTMCandidate) :
    ¬ BoundedSameInputAt M := by
  rintro ⟨fuel,code,h⟩
  have hlen := rejectCircuit_strictly_expands M (selfInputFuel fuel code)
  rw [← h] at hlen
  exact Nat.lt_irrefl _ hlen

def zeroCandidate : PolyDTMCandidate where
  stateCount := 0
  machine := { initial := 0, blank := none, transition := fun q a => (q,a,.stay), halting := fun _ => true }
  blank_none := rfl
  accepting := fun _ => false
  timeBound := fun _ => 0
  time_poly := ⟨0,0,fun _ => by simp⟩

theorem row1553_refuted : ¬ OPEN_MATH_BOUNDED_SAME_INPUT := by
  intro H
  exact no_boundedSameInputAt zeroCandidate (H zeroCandidate)

#print axioms rejectCircuit_strictly_expands
#print axioms no_boundedSameInputAt
#print axioms row1553_refuted
end MCore.Real.P02BoundedOpenMathRefutation
