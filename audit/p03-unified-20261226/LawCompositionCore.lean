namespace P03LawCompositionCore

theorem three_laws_iff (A B C : Prop) (ab : A ↔ B) (bc : B ↔ C) :
    (A ↔ B) ∧ (B ↔ C) ∧ (A ↔ C) :=
  ⟨ab, bc, ab.trans bc⟩

theorem all_from_first (A B C : Prop) (ab : A ↔ B) (bc : B ↔ C)
    (ha : A) : A ∧ B ∧ C :=
  ⟨ha, ab.mp ha, bc.mp (ab.mp ha)⟩

theorem all_from_second (A B C : Prop) (ab : A ↔ B) (bc : B ↔ C)
    (hb : B) : A ∧ B ∧ C :=
  ⟨ab.mpr hb, hb, bc.mp hb⟩

theorem all_from_third (A B C : Prop) (ab : A ↔ B) (bc : B ↔ C)
    (hc : C) : A ∧ B ∧ C :=
  ⟨ab.mpr (bc.mpr hc), bc.mpr hc, hc⟩

theorem all_iff_first (A B C : Prop) (ab : A ↔ B) (bc : B ↔ C) :
    (A ∧ B ∧ C) ↔ A :=
  ⟨fun h => h.1, all_from_first A B C ab bc⟩

theorem no_law_from_equivalence_alone :
    ¬ (∀ A B C : Prop, (A ↔ B) → (B ↔ C) → A ∧ B ∧ C) := by
  intro h
  exact (h False False False Iff.rfl Iff.rfl).1

theorem no_perfect_flip_iff_all (A B C F : Prop) (ab : A ↔ B) (bc : B ↔ C)
    (flip : F ↔ ¬ A) : (¬ F) ↔ A ∧ B ∧ C := by
  constructor
  · intro hn
    have ha : A := Classical.byContradiction (fun hna => hn (flip.mpr hna))
    exact all_from_first A B C ab bc ha
  · intro h hf
    exact (flip.mp hf) h.1

#print axioms three_laws_iff
#print axioms all_from_first
#print axioms all_from_second
#print axioms all_from_third
#print axioms all_iff_first
#print axioms no_law_from_equivalence_alone
#print axioms no_perfect_flip_iff_all

end P03LawCompositionCore
