import MCore.Real.P01RawCubicTotalizationProducer

namespace MCore.Real.P01PhysicalTapeSpace

open CanonicalFinalProof P01CheckedVerifierCompositeNTM P01WitnessPreservingPrep
open P01ExactVerifierGlobalBudget P01NTMRunLaws

def tapeCells {A : Type} (t : Tape A) : Nat := t.left.length + t.right.length + 1

theorem cells_write {A : Type} (t : Tape A) (a : A) :
    tapeCells (t.write a) = tapeCells t := rfl

theorem cells_move {A : Type} (blank : A) (d : Direction) (t : Tape A) :
    tapeCells (t.move blank d) ≤ tapeCells t + 1 := by
  cases t with
  | mk l h r =>
    cases d <;> cases l <;> cases r <;> simp [Tape.move,tapeCells] <;> omega

theorem cells_stepBranch {S A : Type} (M : NTM S A) (c : Configuration S A)
    (ch : S × A × Direction) :
    tapeCells (M.stepBranch c ch).tape ≤ tapeCells c.tape+1 := by
  rcases ch with ⟨q,a,d⟩
  simpa [NTM.stepBranch,cells_write] using cells_move M.blank d (c.tape.write a)

theorem cells_successor {S A : Type} (M : NTM S A) (c z : Configuration S A)
    (h : z ∈ M.successors c) :
    tapeCells z.tape ≤ tapeCells c.tape+1 := by
  unfold NTM.successors at h
  rcases List.mem_map.mp h with ⟨ch,_,rfl⟩
  exact cells_stepBranch M c ch

theorem cells_runBranches {S A : Type} (M : NTM S A) (t : Nat)
    (xs : List (Configuration S A)) (b : Nat)
    (h : ∀ c ∈ xs, tapeCells c.tape ≤ b)
    (z : Configuration S A) (hz : z ∈ M.runBranches t xs) :
    tapeCells z.tape ≤ b+t := by
  induction t generalizing xs b with
  | zero => simpa [NTM.runBranches] using h z hz
  | succ t ih =>
    rw [runBranches_succ] at hz
    have hnext :
        ∀ c ∈ xs.filter (fun c => M.accepting c.state || M.rejecting c.state) ++
            (xs.filter (fun c => !(M.accepting c.state || M.rejecting c.state))).flatMap M.successors,
          tapeCells c.tape ≤ b+1 := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · have q := h c (List.mem_filter.mp hc).1
        omega
      · rcases List.mem_flatMap.mp hc with ⟨p,hp,hc⟩
        have hp' := h p (List.mem_filter.mp hp).1
        have hstep := cells_successor M p c hc
        omega
    have q := ih _ (b+1) hnext hz
    omega

theorem prepared_cells_le (source witness : BitString) (hw : witness.length = source.length) :
    tapeCells (preparedTape witness source) ≤ 2*(source.length+1) := by
  cases source with
  | nil => simp at hw; simp [preparedTape,tapeCells,hw]
  | cons b bs => simp [preparedTape,tapeCells] at *; omega

/-- The exact cubic verifier's tape has at most its initial 2(n+1)
represented cells plus one new cell per step. This is a real physical space
upper bound for every reachable branch, not a separate machine assumption. -/
def verifierSpaceBound : TimeBound :=
  fun n => 2*(n+1) + checkedVerifierExactTimeBound n

theorem verifier_space_bound (source witness : BitString) (hw : witness.length = source.length)
    (t : Nat) (ht : t ≤ checkedVerifierExactTimeBound source.length)
    (z : Configuration CheckedVerifierState (Option Bool))
    (hz : z ∈ checkedVerifierMachine.runBranches t
      [{state := checkedVerifierMachine.initial, tape := preparedTape witness source}]) :
    tapeCells z.tape ≤ verifierSpaceBound source.length := by
  have h := cells_runBranches checkedVerifierMachine t
    [{state := checkedVerifierMachine.initial, tape := preparedTape witness source}]
    (2*(source.length+1)) (by
      intro c hc
      simp only [List.mem_singleton] at hc
      subst c
      exact prepared_cells_le source witness hw) z hz
  unfold verifierSpaceBound
  omega

theorem verifier_space_poly : PolynomialTimeBound verifierSpaceBound := by
  refine ⟨8194,3,?_⟩
  intro n
  have h : n+1 ≤ (n+1)^3 := by
    calc
      n+1 ≤ (n+1)*(n+1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ ((n+1)*(n+1))*(n+1) := Nat.le_mul_of_pos_right _ (by omega)
      _ = (n+1)^3 := by simp [Nat.pow_succ]
  unfold verifierSpaceBound checkedVerifierExactTimeBound
  omega

#print axioms verifier_space_bound
#print axioms verifier_space_poly
end MCore.Real.P01PhysicalTapeSpace
