import MCore.Real.P01RawGlobalBudgetLift
import MCore.Real.P01CheckedVerifierManualFiniteState
import MCore.Real.P01CheckedVerifierDeterminism
import MCore.Real.P01FullVerifierMachine
import MCore.Real.P01FullVerifierPhysical

namespace MCore.Real.P01FixedVerifierDeterminization
open CanonicalFinalProof

variable {k : Nat} {Sym : Type}

def liftState (q : Fin k) : Fin (k+1) := ⟨q.val, by omega⟩
def deadState (k : Nat) : Fin (k+1) := ⟨k, by omega⟩
def unliftState (q : Fin (k+1)) : Option (Fin k) :=
  if h : q.val < k then some ⟨q.val,h⟩ else none
@[simp] theorem unlift_lift (q : Fin k) : unliftState (liftState q) = some q := by
  simp [unliftState,liftState,q.isLt]
@[simp] theorem unlift_dead : unliftState (deadState k) = none := by simp [unliftState,deadState]

def liftConfig (c : Configuration (Fin k) Sym) : Configuration (Fin (k+1)) Sym :=
  ⟨liftState c.state,c.tape⟩

def detMachine (M : NTM (Fin k) Sym) : TM (Fin (k+1)) Sym where
  initial := liftState M.initial
  blank := M.blank
  transition := fun q a =>
    match unliftState q with
    | none => (deadState k,a,.stay)
    | some q =>
      match (M.transition q a).head? with
      | none => (deadState k,a,.stay)
      | some (r,b,d) => (liftState r,b,d)
  halting := fun q =>
    match unliftState q with
    | none => true
    | some q => M.accepting q || M.rejecting q

def detAccepting (M : NTM (Fin k) Sym) : Fin (k+1) → Bool := fun q =>
  match unliftState q with
  | none => false
  | some q => M.accepting q

@[simp] theorem det_halt_lift (M : NTM (Fin k) Sym) (q : Fin k) :
    (detMachine M).halting (liftState q) = (M.accepting q || M.rejecting q) := by
  simp [detMachine]
@[simp] theorem det_halt_dead (M : NTM (Fin k) Sym) :
    (detMachine M).halting (deadState k) = true := by simp [detMachine]
@[simp] theorem det_accept_lift (M : NTM (Fin k) Sym) (q : Fin k) :
    detAccepting M (liftState q) = M.accepting q := by simp [detAccepting]
@[simp] theorem det_accept_dead (M : NTM (Fin k) Sym) :
    detAccepting M (deadState k) = false := by simp [detAccepting]

theorem run_dead (M : NTM (Fin k) Sym) (n : Nat) (c : Configuration (Fin (k+1)) Sym)
    (h : c.state = deadState k) : (detMachine M).run n c = c := by
  cases n <;> simp [TM.run,h]

theorem run_empty (M : NTM (Fin k) Sym) (n : Nat) : M.runBranches n [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [NTM.runBranches] using ih

/-- Exact deterministic simulation: at most one NTM branch; absence maps to explicit halted rejecting sink. -/
theorem deterministic_run (M : NTM (Fin k) Sym)
    (hdet : ∀ q a, (M.transition q a).length ≤ 1) :
    ∀ n (c : Configuration (Fin k) Sym),
    let d := (detMachine M).run n (liftConfig c)
    let xs := M.runBranches n [c]
    (xs = [] ∧ d.state = deadState k) ∨
      ∃ z, xs = [z] ∧ d = liftConfig z := by
  intro n
  induction n with
  | zero =>
    intro c
    exact Or.inr ⟨c,rfl,rfl⟩
  | succ n ih =>
    intro c
    have hh : (detMachine M).halting (liftConfig c).state =
        (M.accepting c.state || M.rejecting c.state) := by simp [liftConfig]
    cases hstop : M.accepting c.state || M.rejecting c.state
    · have hd : (detMachine M).halting (liftConfig c).state = false := hh.trans hstop
      have hn : ¬ P01NTMRunLaws.Halted M c := by simp [P01NTMRunLaws.Halted,hstop]
      cases htr : M.transition c.state c.tape.head with
      | nil =>
        have hs : (detMachine M).step (liftConfig c) =
            ⟨deadState k,c.tape⟩ := by
          simp [TM.step,detMachine,liftConfig,htr,Tape.move,Tape.write]
        simp only [TM.run,hd,Bool.false_eq_true,if_false,hs]
        rw [run_dead M n _ rfl]
        left
        constructor
        · rw [P01NTMRunLaws.runBranches_singleton_active M n c hn]
          simp [NTM.successors,htr,run_empty]
        · rfl
      | cons tr rest =>
        have hlen := hdet c.state c.tape.head
        rw [htr] at hlen
        have hrest : rest = [] := by
          cases rest with
          | nil => rfl
          | cons a l => simp at hlen
        subst rest
        have hs : (detMachine M).step (liftConfig c) =
            liftConfig (M.stepBranch c tr) := by
          rcases tr with ⟨q,a,d⟩
          simp [TM.step,detMachine,liftConfig,htr,NTM.stepBranch]
        simp only [TM.run,hd,Bool.false_eq_true,if_false,hs]
        rw [P01NTMRunLaws.runBranches_singleton_active M n c hn]
        simpa [NTM.successors,htr] using ih (M.stepBranch c tr)
    · have hd : (detMachine M).halting (liftConfig c).state = true := hh.trans hstop
      right
      refine ⟨c,?_,?_⟩
      · exact P01NTMRunLaws.runBranches_singleton_halted M (n+1) c hstop
      · simp [TM.run,hd]

theorem det_halts_of_ntm_halts (M : NTM (Fin k) Sym)
    (hdet : ∀ q a, (M.transition q a).length ≤ 1)
    (n : Nat) (c : Configuration (Fin k) Sym) (h : M.HaltsWithin n c) :
    (detMachine M).HaltsWithin n (liftConfig c) := by
  rcases deterministic_run M hdet n c with ⟨_,hd⟩ | ⟨z,hz,hd⟩
  · simp [TM.HaltsWithin,hd]
  · have ha := h z (by simp [hz])
    unfold TM.HaltsWithin
    rw [hd]
    simp [liftConfig]
    rcases ha with h | h <;> simp [h]

theorem det_accept_iff (M : NTM (Fin k) Sym)
    (hdet : ∀ q a, (M.transition q a).length ≤ 1)
    (n : Nat) (c : Configuration (Fin k) Sym) :
    detAccepting M ((detMachine M).run n (liftConfig c)).state = true ↔
      M.AcceptsWithin n c := by
  rcases deterministic_run M hdet n c with ⟨hz,hd⟩ | ⟨z,hz,hd⟩
  · simp [NTM.AcceptsWithin,hz,hd]
  · rw [hd]
    simp [liftConfig,NTM.AcceptsWithin,hz]

#print axioms deterministic_run
#print axioms det_halts_of_ntm_halts
#print axioms det_accept_iff
end MCore.Real.P01FixedVerifierDeterminization
