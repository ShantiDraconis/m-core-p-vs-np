import MCore.Research.SemanticDomains

namespace MCore.Research.ZeroAlgebra

open SemanticDomains

universe u v w

def CommonZeros {I : Type u} {A : Type v} {B : Type w}
    (f : I → A → B) (z : B) : Set A :=
  {x | ∀ i, f i x = z}

def AnyZeros {I : Type u} {A : Type v} {B : Type w}
    (f : I → A → B) (z : B) : Set A :=
  {x | ∃ i, f i x = z}

theorem commonZeros_iff {I : Type u} {A : Type v} {B : Type w}
    (f : I → A → B) (z : B) (x : A) :
    x ∈ CommonZeros f z ↔ ∀ i, x ∈ ZeroSet (f i) z := Iff.rfl

theorem anyZeros_iff {I : Type u} {A : Type v} {B : Type w}
    (f : I → A → B) (z : B) (x : A) :
    x ∈ AnyZeros f z ↔ ∃ i, x ∈ ZeroSet (f i) z := Iff.rfl

theorem common_subset_any {I : Type u} {A : Type v} {B : Type w}
    (i : I) (f : I → A → B) (z : B) :
    CommonZeros f z ⊆ AnyZeros f z := by
  intro x hx
  exact ⟨i, hx i⟩

theorem zero_add {R : Type u} [AddZeroClass R] {A : Type v}
    (f g : A → R) (x : A)
    (hf : f x = 0) (hg : g x = 0) :
    f x + g x = 0 := by rw [hf, hg, zero_add]

theorem zero_mul_iff {R : Type u} [MulZeroClass R] [NoZeroDivisors R]
    {A : Type v} (f g : A → R) (x : A) :
    f x * g x = 0 ↔ f x = 0 ∨ g x = 0 := by
  constructor
  · exact eq_zero_or_eq_zero_of_mul_eq_zero
  · rintro (h | h)
    · rw [h, zero_mul]
    · rw [h, mul_zero]

def naturals : NumericDomain := ⟨Nat, .natural, 0⟩
def integers : NumericDomain := ⟨Int, .integer, 0⟩

#print axioms MCore.Research.ZeroAlgebra.commonZeros_iff
#print axioms MCore.Research.ZeroAlgebra.zero_mul_iff

end MCore.Research.ZeroAlgebra
