import MCore.Research.FailOpen

namespace MCore.Research.SemanticDomains

inductive MathStatus where
  | openMath | closedMath
  deriving DecidableEq, Repr

inductive BridgeStatus where
  | openBridge | closedBridge
  deriving DecidableEq, Repr

def mathCert : MathStatus → Bool
  | .openMath => false
  | .closedMath => true

def bridgeCert : BridgeStatus → Bool
  | .openBridge => false
  | .closedBridge => true

def researchAllowed (_ : MathStatus) (_ : BridgeStatus) : Bool := true

def jointCert (m : MathStatus) (b : BridgeStatus) : Bool :=
  mathCert m && bridgeCert b

theorem jointCert_exact (m : MathStatus) (b : BridgeStatus) :
    jointCert m b = true ↔ m = .closedMath ∧ b = .closedBridge := by
  cases m <;> cases b <;> decide

theorem research_total (m : MathStatus) (b : BridgeStatus) :
    researchAllowed m b = true := rfl

inductive GrammarClass where
  | term | proposition | operator | law | theorem | bridge
  deriving DecidableEq, Repr

inductive NumericClass where
  | natural | integer | rational | real | complex | extension
  deriving DecidableEq, Repr

universe u v w

structure NumericDomain where
  carrier : Type u
  kind : NumericClass
  zero : carrier

def ZeroSet {A : Type u} {B : Type v} (f : A → B) (z : B) : Set A :=
  {x | f x = z}

theorem zeroSet_iff {A : Type u} {B : Type v}
    (f : A → B) (z : B) (x : A) :
    x ∈ ZeroSet f z ↔ f x = z := Iff.rfl

theorem zeroSet_transport {A : Type u} {B : Type v} {C : Type w}
    (f : A → B) (g : B → C) (z : B) (w : C)
    (h : g z = w) {x : A} (hx : x ∈ ZeroSet f z) :
    x ∈ ZeroSet (g ∘ f) w := by
  change f x = z at hx
  change g (f x) = w
  rw [hx, h]

theorem zeroSet_reflect {A : Type u} {B : Type v} {C : Type w}
    (f : A → B) (g : B → C) (z : B)
    (hg : Function.Injective g) (x : A) :
    x ∈ ZeroSet (g ∘ f) (g z) ↔ x ∈ ZeroSet f z := by
  change g (f x) = g z ↔ f x = z
  exact ⟨fun h => hg h, fun h => congrArg g h⟩

structure ClosedMath (P : Prop) where
  proof : P

structure ClosedBridge (P Q : Prop) where
  transfer : P → Q

def applyBridge {P Q : Prop} (m : ClosedMath P) (b : ClosedBridge P Q) :
    ClosedMath Q := ⟨b.transfer m.proof⟩

#print axioms MCore.Research.SemanticDomains.jointCert_exact
#print axioms MCore.Research.SemanticDomains.zeroSet_reflect

end MCore.Research.SemanticDomains
