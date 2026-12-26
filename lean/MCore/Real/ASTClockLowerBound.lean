import MCore.Real.FinalExternalCanonical
import MCore.Real.ASTClockLocality

namespace MCore.Real.ASTClock
open MCore.CircuitK1
open CanonicalFinalProof CanonicalCircuitBits FinalExternalCanonical

def bad (n : Nat) : Circuit := .and (.input n) (.not (.input n))
def good (n : Nat) : Circuit := .and (.input n) (.not (.input (n+1)))

theorem bad_size (n : Nat) : CircuitK1.size (bad n) = 4 := rfl
theorem good_size (n : Nat) : CircuitK1.size (good n) = 4 := rfl

theorem bad_not_sat (n : Nat) : ¬ SATLanguage (bad n) := by
  rintro ⟨_,σ,h⟩
  cases hσ : σ n <;> simp [bad,evalCircuit,hσ] at h

theorem good_sat (n : Nat) : SATLanguage (good n) := by
  refine ⟨⟨trivial,trivial⟩, fun i => i == n, ?_⟩
  simp [good,evalCircuit]

theorem unary_length (n : Nat) : (encodeNat n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [encodeNat,ih]

/-- The answer depends on a second variable identifier that occurs beyond
the machine's fixed fuel for a four-node AST. -/
theorem pair_local (M : CanonicalPolyDTMCandidate) (n : Nat) :
    Local n (M.encode (bad n)) (M.encode (good n)) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  let pref : List (Option Bool) :=
    ([false,false,false,false,false] ++ encodeNat n).map some
  have hp : n ≤ pref.length := by
    simp [pref,unary_length]; omega
  change (List.take n (([false,false,false,false,false] ++ encodeNat n ++
    encodeCircuit (.not (.input n))).map some)) =
    (List.take n (([false,false,false,false,false] ++ encodeNat n ++
    encodeCircuit (.not (.input (n+1)))).map some))
  simp only [List.map_append]
  have h1 := List.take_append_of_le_length (l₁:=pref)
    (l₂:=(encodeCircuit (.not (.input n))).map some) hp
  have h2 := List.take_append_of_le_length (l₁:=pref)
    (l₂:=(encodeCircuit (.not (.input (n+1)))).map some) hp
  simpa only [pref,List.map_append] using h1.trans h2.symm

theorem row775_exact : CanonicalUniversalSATFailure := by
  intro M
  let n := M.timeBound 4
  classical
  by_cases hb : M.CorrectAt SATLanguage (bad n)
  · refine ⟨good n,?_⟩
    intro hg
    have hs := local_run M.machine n (M.encode (bad n)) (M.encode (good n)) (pair_local M n)
    unfold CanonicalPolyDTMCandidate.CorrectAt at hb hg
    rw [bad_size] at hb
    rw [good_size] at hg
    change (M.machine.HaltsWithin n (M.encode (bad n))) ∧
      (M.accepting (M.machine.run n (M.encode (bad n))).state = true ↔ SATLanguage (bad n)) at hb
    change (M.machine.HaltsWithin n (M.encode (good n))) ∧
      (M.accepting (M.machine.run n (M.encode (good n))).state = true ↔ SATLanguage (good n)) at hg
    have ha := hg.2.mpr (good_sat n)
    rw [←hs] at ha
    exact bad_not_sat n (hb.2.mp ha)
  · exact ⟨bad n,hb⟩

theorem row1037_exact : CanonicalSATNotInP :=
  canonical_universal_failure_implies_not_in_p row775_exact

#print axioms pair_local
#print axioms row775_exact
#print axioms row1037_exact
end MCore.Real.ASTClock
