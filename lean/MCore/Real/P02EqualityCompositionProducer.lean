import MCore.Real.P02EqualityCompositionUnified
import MCore.Real.P02DeterministicSequential

namespace MCore.Real.P02EqualityCompositionProducer
open CanonicalFinalProof P01IntegratedAssembly P02DeterministicSequential
open P02EqualityBranchMaterialFrontier P02EqualityCompositionUnified

theorem pow_size_bound (n d e b : Nat) (l : Nat)
    (h : l ≤ d * (n+1)^e) :
    (l+1)^b ≤ (d+1)^b * (n+1)^(e*b) := by
  have hp : 1 ≤ (n+1)^e := Nat.pow_pos (by omega)
  have h1 : l+1 ≤ (d+1)*(n+1)^e := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have hpw := Nat.pow_le_pow_left h1 b
  simpa [Nat.mul_pow, Nat.pow_mul] using hpw

/-- The concrete two-phase machine first computes the reduction exactly on
the canonical tape, then runs the supplied SAT decider. Its second-phase clock
is evaluated at the certified polynomial upper bound for output length. -/
def row634_exact : DeterministicReductionComposition where
  lift := by
    intro L R C hSAT
    rcases hSAT with ⟨D⟩
    let A := C.computation.machine
    let B := D.candidate.machine
    let a := C.computation.stateCount
    let b := D.candidate.stateCount
    have hblank : A.blank = B.blank :=
      C.computation.blank_none.trans D.candidate.blank_none.symm
    rcases D.candidate.time_poly with ⟨cb,eb,hBpoly⟩
    let d := C.size.coefficient
    let e := C.size.exponent
    let cap : TimeBound := fun n => (cb*(d+1)^eb)*(n+1)^(e*eb)
    have hcap : PolynomialTimeBound cap := ⟨cb*(d+1)^eb,e*eb, fun _ => Nat.le_refl _⟩
    let time : TimeBound := fun n => C.computation.timeBound n + 1 + cap n
    let seq := sequential A B
    let enc := sumToFin a b
    let dec := finToSum a b
    let M := relabelTM seq enc dec
    let acc : Fin (a+b+1+1) → Bool := fun q =>
      match dec q with
      | .inl _ => false
      | .inr r => D.candidate.accepting r
    refine ⟨{ candidate := { stateCount := a+b+1, machine := M, blank_none := C.computation.blank_none, accepting := acc, timeBound := time, time_poly := poly_seq _ _ C.computation.time_poly hcap }, decides := ?_ }⟩
    intro x
    let y := C.semantic.reduce x
    let cA := initialTMConfig A x
    let cB := initialTMConfig B y
    let tA := C.computation.timeBound x.length
    let tB := D.candidate.timeBound y.length
    have hA : A.HaltsWithin tA cA := C.computation.halts x
    have hTape : (A.run tA cA).tape = inputTape y := C.computation.computes x
    have hD := D.decides y
    have hB : B.HaltsWithin tB cB := hD.1
    have hAcc : D.candidate.accepting (B.run tB cB).state = true ↔ CanonicalSAT y := hD.2
    have hCapB : tB ≤ cap x.length := by
      have h1 := pow_size_bound x.length d e eb y.length (C.size.length_le x)
      have h2 := Nat.mul_le_mul_left cb h1
      unfold tB cap
      exact Nat.le_trans (hBpoly y.length) (by simpa [Nat.mul_assoc] using h2)
    obtain ⟨k,hk,hr⟩ := handoff A B tA cA hA
    have hr' : seq.run k (tag Sum.inl cA) = tag Sum.inr cB := by
      simpa [seq,cB,initialTMConfig,hTape] using hr
    let used := k+tB
    have hUsed : used ≤ time x.length := by unfold used time; omega
    have hRun : seq.run used (tag Sum.inl cA) = tag Sum.inr (B.run tB cB) := by
      unfold used
      rw [tm_run_add,hr']
      exact run_right A B hblank tB cB
    have hStop : seq.halting (tag Sum.inr (B.run tB cB)).state = true := hB
    have hFinal : seq.run (time x.length) (tag Sum.inl cA) = tag Sum.inr (B.run tB cB) := by
      rw [show time x.length = used + (time x.length-used) by omega,tm_run_add,hRun]
      exact tm_run_halted seq _ hStop _
    have hRFin : M.run (time x.length) (initialTMConfig M x) =
        tag enc (tag Sum.inr (B.run tB cB)) := by
      have h := relabel_run seq enc dec (finToSum_sumToFin a b) (time x.length) (tag Sum.inl cA)
      rw [hFinal] at h
      exact h
    change M.HaltsWithin (time x.length) (initialTMConfig M x) ∧
      (acc (M.run (time x.length) (initialTMConfig M x)).state = true ↔ L x)
    unfold TM.HaltsWithin
    rw [hRFin]
    have hinv : dec (enc (Sum.inr (B.run tB cB).state)) = Sum.inr (B.run tB cB).state :=
      finToSum_sumToFin a b _
    constructor
    · change seq.halting (dec (enc (Sum.inr (B.run tB cB).state))) = true
      rw [hinv]
      exact hStop
    · change (match dec (enc (Sum.inr (B.run tB cB).state)) with
        | .inl _ => false
        | .inr r => D.candidate.accepting r) = true ↔ L x
      rw [hinv]
      exact hAcc.trans (C.semantic.correct x).symm

theorem row634_consumer : PriorityCompositionFormula :=
  unified_implies_priority row634_exact

#print axioms row634_exact
#print axioms row634_consumer

end MCore.Real.P02EqualityCompositionProducer
