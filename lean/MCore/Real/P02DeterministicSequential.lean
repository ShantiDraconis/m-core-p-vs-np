import MCore.Real.P01IntegratedAssembly

namespace MCore.Real.P02DeterministicSequential

open CanonicalFinalProof P01IntegratedAssembly

variable {S T Sym : Type}

def tag (f : S → T) (c : Configuration S Sym) : Configuration T Sym :=
  ⟨f c.state, c.tape⟩

theorem tm_run_add (M : TM S Sym) (a b : Nat) (c : Configuration S Sym) :
    M.run (a+b) c = M.run b (M.run a c) := by
  induction a generalizing c with
  | zero => simp [TM.run]
  | succ a ih =>
    rw [show a+1+b = (a+b)+1 by omega]
    simp only [TM.run]
    split <;> rename_i h
    · have fix : ∀ n, M.run n c = c := by
        intro n
        cases n <;> simp [TM.run,h]
      rw [fix]
    · exact ih _

theorem tm_run_halted (M : TM S Sym) (c : Configuration S Sym)
    (h : M.halting c.state = true) (n : Nat) : M.run n c = c := by
  cases n <;> simp [TM.run,h]

def sequential (A : TM S Sym) (B : TM T Sym) : TM (Sum S T) Sym where
  initial := .inl A.initial
  blank := A.blank
  transition := fun q s =>
    match q with
    | .inl qA =>
      if A.halting qA then (.inr B.initial, s, .stay)
      else let t := A.transition qA s; (.inl t.1,t.2)
    | .inr qB =>
      let t := B.transition qB s; (.inr t.1,t.2)
  halting := fun q =>
    match q with
    | .inl _ => false
    | .inr qB => B.halting qB

theorem handoff (A : TM S Sym) (B : TM T Sym) (t : Nat)
    (c : Configuration S Sym) (h : A.HaltsWithin t c) :
    ∃ k ≤ t+1, (sequential A B).run k (tag Sum.inl c) =
      tag Sum.inr ⟨B.initial,(A.run t c).tape⟩ := by
  induction t generalizing c with
  | zero =>
    refine ⟨1,by omega,?_⟩
    have ha : A.halting c.state = true := h
    simp [sequential,tag,TM.run,TM.step,ha,Tape.write,Tape.move]
  | succ t ih =>
    cases ha : A.halting c.state with
    | true =>
      refine ⟨1,by omega,?_⟩
      simp [sequential,tag,TM.run,TM.step,ha,Tape.write,Tape.move]
    | false =>
      have ht : A.HaltsWithin t (A.step c) := by
        simpa [TM.run,ha,TM.HaltsWithin] using h
      obtain ⟨k,hk,hr⟩ := ih (A.step c) ht
      refine ⟨k+1,by omega,?_⟩
      simpa [TM.run,TM.step,sequential,tag,ha] using hr

theorem run_right (A : TM S Sym) (B : TM T Sym) (hblank : A.blank = B.blank)
    (t : Nat) (c : Configuration T Sym) :
    (sequential A B).run t (tag Sum.inr c) = tag Sum.inr (B.run t c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    cases h : B.halting c.state <;>
      simp [TM.run,sequential,tag,h,TM.step,hblank] at *
    simpa [TM.step,tag,hblank] using ih (B.step c)

def relabelTM (A : TM S Sym) (enc : S → T) (dec : T → S) : TM T Sym where
  initial := enc A.initial
  blank := A.blank
  transition := fun q s => let t := A.transition (dec q) s; (enc t.1,t.2)
  halting := fun q => A.halting (dec q)

theorem relabel_run (A : TM S Sym) (enc : S → T) (dec : T → S)
    (hinv : ∀ q, dec (enc q) = q) (t : Nat) (c : Configuration S Sym) :
    (relabelTM A enc dec).run t (tag enc c) = tag enc (A.run t c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    cases h : A.halting c.state <;>
      simp [TM.run,relabelTM,tag,hinv,h,TM.step] at *
    simpa [TM.step,tag] using ih (A.step c)

#print axioms handoff
#print axioms run_right
#print axioms relabel_run
end MCore.Real.P02DeterministicSequential
