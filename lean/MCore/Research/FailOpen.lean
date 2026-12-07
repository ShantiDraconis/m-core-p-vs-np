import MCore

namespace MCore.Research.FailOpen

inductive Gate where
  | openMath | candidate | conditional | refuted | verified
  deriving DecidableEq, Repr

def explore (_ : Gate) : Bool := true

def certify : Gate → Bool
  | .verified => true
  | _ => false

def compose (a b : Gate) : Bool :=
  certify a && certify b

theorem exploration_total (g : Gate) : explore g = true := rfl

theorem certification_exact (g : Gate) :
    certify g = true ↔ g = .verified := by
  cases g <;> decide

theorem composition_exact (a b : Gate) :
    compose a b = true ↔ a = .verified ∧ b = .verified := by
  cases a <;> cases b <;> decide

theorem independent_research (a b : Gate) :
    explore a = explore b := rfl

-- Actual proof evidence, independent of administrative gate labels.
structure Certified (P : Prop) where
  proof : P

def integrate {P Q : Prop} (p : Certified P) (q : Certified Q) :
    Certified (P ∧ Q) := ⟨⟨p.proof, q.proof⟩⟩

def transport {P Q : Prop} (f : P → Q) (p : Certified P) :
    Certified Q := ⟨f p.proof⟩

theorem pointwise_transport {A : Type} {P Q : A → Prop}
    (f : ∀ x, P x → Q x) (h : ∀ x, P x) : ∀ x, Q x :=
  fun x => f x (h x)

#print axioms MCore.Research.FailOpen.composition_exact
#print axioms MCore.Research.FailOpen.pointwise_transport

end MCore.Research.FailOpen
