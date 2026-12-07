import Mathlib

namespace MCore.Research.ClosureCalculus

universe u v

inductive Evidence (P : Prop) : Type
  | pending
  | proved (h : P)
  | refuted (h : ¬ P)

def certified {P : Prop} : Evidence P → Bool
  | .proved _ => true
  | _ => false

theorem sound {P : Prop} (e : Evidence P) (h : certified e = true) : P := by
  cases e with
  | pending => simp [certified] at h
  | proved hp => exact hp
  | refuted hn => simp [certified] at h

def transport {P Q : Prop} (f : P → Q) : Evidence P → Evidence Q
  | .proved h => .proved (f h)
  | _ => .pending

theorem close_equiv {P Q : Prop} (h : P ↔ Q) (hq : Q) : P := h.mpr hq

theorem close_cases {P Q : Prop} (h₁ : Q → P) (h₂ : ¬ Q → P) : P := by
  classical
  by_cases h : Q
  · exact h₁ h
  · exact h₂ h

theorem close_induction (P : Nat → Prop) (h0 : P 0)
    (hs : ∀ n, P n → P (n+1)) : ∀ n, P n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => exact hs n ih

theorem close_cover {A : Type u} {I : Type v} (P : A → Prop)
    (S : I → Set A) (cover : ∀ x, ∃ i, x ∈ S i)
    (localProof : ∀ i x, x ∈ S i → P x) : ∀ x, P x := by
  intro x
  obtain ⟨i, hi⟩ := cover x
  exact localProof i x hi

theorem pointwise_residual {A : Type u} {B : Type v}
    (correct : A → B → Prop) :
    (∀ a, ∃ b, ¬ correct a b) ↔ ¬ ∃ a, ∀ b, correct a b := by
  classical
  push_neg
  rfl

theorem close_by_witness {A : Type u} {B : Type v}
    (correct : A → B → Prop) (w : A → B)
    (hw : ∀ a, ¬ correct a (w a)) :
    ∀ a, ∃ b, ¬ correct a b := fun a => ⟨w a, hw a⟩

theorem zero_exclusion {A : Type u} {R : Type v} [Zero R]
    (f : A → R) (P : A → Prop)
    (h : ∀ x, P x → f x ≠ 0) :
    ∀ x, f x = 0 → ¬ P x :=
  fun x hz hp => h x hp hz

theorem zero_identification {A : Type u} {R : Type v} [Zero R]
    (f : A → R) (P : A → Prop)
    (h : ∀ x, f x = 0 ↔ P x) :
    {x | f x = 0} = {x | P x} := by
  ext x
  exact h x

#print axioms MCore.Research.ClosureCalculus.sound
#print axioms MCore.Research.ClosureCalculus.close_cover
#print axioms MCore.Research.ClosureCalculus.pointwise_residual
#print axioms MCore.Research.ClosureCalculus.close_by_witness

end MCore.Research.ClosureCalculus
