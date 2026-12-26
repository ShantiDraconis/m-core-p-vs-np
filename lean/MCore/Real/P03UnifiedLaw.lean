import MCore.Real.P03PerfectFlipDichotomy

/-!
One exact P03 law bundle. The original three statements and witnesses are preserved.
The existing equivalences are consumed, not assumed as new axioms.
No unconditional inhabitant is claimed: one law, or exclusion of ExistsPerfectFlip,
is still a genuine mathematical obligation.
-/
namespace MCore.Real.P03UnifiedLaw

open P03RangeFailureFrontier P03TerminalSemanticBridge P03OpenMathFrontier
open P03PerfectFlipDichotomy

theorem rangeFailure_iff_crossOrbit :
    RangeFailureLaw ↔ CrossOrbitFullInputLaw :=
  rangeFailureLaw_iff_fullRunAcceptanceLaw.trans
    full_run_acceptance_law_iff_cross_orbit_law

theorem three_laws_pairwise :
    (RangeFailureLaw ↔ FullRunAcceptanceLaw) ∧
    (FullRunAcceptanceLaw ↔ CrossOrbitFullInputLaw) ∧
    (RangeFailureLaw ↔ CrossOrbitFullInputLaw) :=
  ⟨rangeFailureLaw_iff_fullRunAcceptanceLaw,
   full_run_acceptance_law_iff_cross_orbit_law,
   rangeFailure_iff_crossOrbit⟩

theorem all_from_rangeFailure (h : RangeFailureLaw) :
    RangeFailureLaw ∧ FullRunAcceptanceLaw ∧ CrossOrbitFullInputLaw :=
  ⟨h, rangeFailureLaw_iff_fullRunAcceptanceLaw.mp h,
    rangeFailure_iff_crossOrbit.mp h⟩

theorem all_from_fullRun (h : FullRunAcceptanceLaw) :
    RangeFailureLaw ∧ FullRunAcceptanceLaw ∧ CrossOrbitFullInputLaw :=
  ⟨rangeFailureLaw_iff_fullRunAcceptanceLaw.mpr h, h,
    full_run_acceptance_law_iff_cross_orbit_law.mp h⟩

theorem all_from_crossOrbit (h : CrossOrbitFullInputLaw) :
    RangeFailureLaw ∧ FullRunAcceptanceLaw ∧ CrossOrbitFullInputLaw :=
  ⟨rangeFailure_iff_crossOrbit.mpr h,
    full_run_acceptance_law_iff_cross_orbit_law.mpr h, h⟩

theorem all_iff_rangeFailure :
    (RangeFailureLaw ∧ FullRunAcceptanceLaw ∧ CrossOrbitFullInputLaw) ↔ RangeFailureLaw :=
  ⟨fun h => h.1, all_from_rangeFailure⟩

theorem all_iff_no_perfect_flip :
    (RangeFailureLaw ∧ FullRunAcceptanceLaw ∧ CrossOrbitFullInputLaw) ↔ ¬ ExistsPerfectFlip := by
  constructor
  · intro h hf
    exact (existsPerfectFlip_iff_not_rangeFailureLaw.mp hf) h.1
  · intro hn
    have h : RangeFailureLaw := Classical.byContradiction
      (fun hfail => hn (existsPerfectFlip_iff_not_rangeFailureLaw.mpr hfail))
    exact all_from_rangeFailure h

#print axioms rangeFailure_iff_crossOrbit
#print axioms three_laws_pairwise
#print axioms all_from_rangeFailure
#print axioms all_from_fullRun
#print axioms all_from_crossOrbit
#print axioms all_iff_rangeFailure
#print axioms all_iff_no_perfect_flip

end MCore.Real.P03UnifiedLaw
