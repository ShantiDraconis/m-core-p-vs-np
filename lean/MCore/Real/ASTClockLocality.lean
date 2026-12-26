import MCore.Real.CanonicalFinalProof
namespace MCore.Real.ASTClock
open CanonicalFinalProof

def Local {State Symbol : Type} (n : Nat) (a b : Configuration State Symbol) : Prop :=
  a.state = b.state ∧ a.tape.left = b.tape.left ∧ a.tape.head = b.tape.head ∧
  a.tape.right.take n = b.tape.right.take n

theorem local_step {State Symbol : Type} (M : TM State Symbol) (n : Nat)
    (a b : Configuration State Symbol) (H : Local (n+1) a b) :
    Local n (M.step a) (M.step b) := by
  rcases a with ⟨qa,la,ha,ra⟩
  rcases b with ⟨qb,lb,hb,rb⟩
  rcases H with ⟨rfl,rfl,rfl,h⟩
  cases ht : M.transition qa ha with
  | mk q rest =>
    cases rest with
    | mk s dir =>
      cases dir with
      | stay =>
        refine ⟨rfl,?_,?_,?_⟩ <;> simp [TM.step,ht,Tape.write,Tape.move]
        have hh := congrArg (List.take n) h
        simpa [List.take_take,Nat.min_eq_left (by omega : n ≤ n + 1)] using hh
      | left =>
        have hp : List.take n (s :: ra) = List.take n (s :: rb) := by
          cases n with
          | zero => rfl
          | succ k =>
            simp only [List.take_succ_cons,List.cons.injEq,true_and]
            have hh := congrArg (List.take k) h
            simpa [List.take_take,Nat.min_eq_left (by omega : k ≤ k + 1 + 1)] using hh
        cases la <;> simp [TM.step,ht,Tape.write,Tape.move,Local,hp]
      | right =>
        cases ra <;> cases rb <;>
          simp [TM.step,ht,Tape.write,Tape.move,Local] at h ⊢
        exact h

theorem local_run {State Symbol : Type} (M : TM State Symbol) :
    ∀ n (a b : Configuration State Symbol), Local n a b →
    (M.run n a).state = (M.run n b).state := by
  intro n
  induction n with
  | zero => intro a b h; exact h.1
  | succ n ih =>
    intro a b h
    have hh : M.halting a.state = M.halting b.state := congrArg M.halting h.1
    cases ha : M.halting a.state
    · have hb : M.halting b.state = false := hh.symm.trans ha
      simp only [TM.run,ha,hb]
      exact ih _ _ (local_step M n a b h)
    · have hb : M.halting b.state = true := hh.symm.trans ha
      simpa [TM.run,ha,hb] using h.1

#print axioms local_run
end MCore.Real.ASTClock
