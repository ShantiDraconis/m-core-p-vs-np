import MCore.Real.P02EqualityBranchMaterialFrontier
import MCore.Real.P02DeterministicSequential

namespace MCore.Real.P02PhysicalUnaryOutput
open CanonicalFinalProof CanonicalCircuitBits CanonicalSATBoundary
open P02EqualityBranchMaterialFrontier P02DeterministicSequential

/-- A concrete 5-state output primitive. It overwrites n input bits by n true
bits, appends the unary terminator, then prepends the input-node tag 000.
No work tape or additional alphabet is used. -/
def unaryEmitter : TM (Fin 5) (Option Bool) where
  initial := 0
  blank := none
  transition q s :=
    if q = 0 then
      match s with
      | some _ => (0,some true,.right)
      | none => (1,some false,.left)
    else if q = 1 then
      match s with
      | some _ => (1,s,.left)
      | none => (2,some false,.left)
    else if q = 2 then (3,some false,.left)
    else if q = 3 then (4,some false,.stay)
    else (q,s,.stay)
  halting q := q == 4

def scanCfg (i : Nat) (xs : BitString) : Configuration (Fin 5) (Option Bool) :=
  { state := 0, tape := match xs with
    | [] => ⟨List.replicate i (some true), none, []⟩
    | b::bs => ⟨List.replicate i (some true), some b, bs.map some⟩ }

def backCfg (r m : Nat) : Configuration (Fin 5) (Option Bool) :=
  { state := 1, tape := match r with
    | 0 => ⟨[],none,List.replicate m (some true) ++ [some false]⟩
    | r+1 => ⟨List.replicate r (some true),some true,
        List.replicate m (some true) ++ [some false]⟩ }

theorem initial_scan (xs : BitString) :
    initialTMConfig unaryEmitter xs = scanCfg 0 xs := by
  cases xs <;> rfl

theorem scan_step (i : Nat) (b : Bool) (bs : BitString) :
    unaryEmitter.step (scanCfg i (b::bs)) = scanCfg (i+1) bs := by
  cases bs <;> simp [unaryEmitter,TM.step,scanCfg,Tape.write,Tape.move,List.replicate_succ]

theorem scan_run (i : Nat) (xs : BitString) :
    unaryEmitter.run xs.length (scanCfg i xs) = scanCfg (i+xs.length) [] := by
  induction xs generalizing i with
  | nil => simp [TM.run]
  | cons b bs ih =>
    rw [List.length_cons,TM.run]
    change unaryEmitter.run bs.length (unaryEmitter.step (scanCfg i (b::bs))) = _
    rw [scan_step,ih]
    congr 1
    omega

theorem sentinel_step (n : Nat) :
    unaryEmitter.step (scanCfg n []) = backCfg n 0 := by
  cases n <;> simp [unaryEmitter,TM.step,scanCfg,backCfg,Tape.write,Tape.move,List.replicate_succ]

theorem back_step (r m : Nat) :
    unaryEmitter.step (backCfg (r+1) m) = backCfg r (m+1) := by
  cases r <;> simp [unaryEmitter,TM.step,backCfg,Tape.write,Tape.move,List.replicate_succ]

theorem back_run (r m : Nat) :
    unaryEmitter.run r (backCfg r m) = backCfg 0 (m+r) := by
  induction r generalizing m with
  | zero => simp [TM.run]
  | succ r ih =>
    rw [TM.run]
    change unaryEmitter.run r (unaryEmitter.step (backCfg (r+1) m)) = _
    rw [back_step,ih]
    congr 1
    omega

theorem unary_encoding (n : Nat) :
    encodeNat n = List.replicate n true ++ [false] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [encodeNat,ih,List.replicate_succ]

theorem prefix_run (n : Nat) :
    unaryEmitter.run 3 (backCfg 0 n) =
      {state := 4, tape := inputTape (encodeCircuit (.input n))} := by
  simp [TM.run,unaryEmitter,TM.step,backCfg,Tape.write,Tape.move,
    inputTape,encodeCircuit,unary_encoding,List.map_append,List.map_replicate]

theorem emitter_run (x : BitString) :
    unaryEmitter.run (2*x.length+4) (initialTMConfig unaryEmitter x) =
      {state := 4, tape := inputTape (encodeCircuit (.input x.length))} := by
  rw [initial_scan, show 2*x.length+4 = x.length+(1+(x.length+3)) by omega,
    tm_run_add,scan_run,Nat.zero_add,tm_run_add,TM.run]
  change unaryEmitter.run (x.length+3) (unaryEmitter.step (scanCfg x.length [])) = _
  rw [sentinel_step,tm_run_add,back_run,Nat.zero_add,prefix_run]

/-- A genuine physical reduction for every realization of the always-true
language. Each input length selects a satisfiable input-variable circuit; the
machine above emits that exact canonical tape with linear time and size. -/
def unarySemantic {L : BitLanguage} (R : PolyNTMRealization L) (h : ∀ x, L x) :
    SemanticReduction R where
  reduce x := encodeCircuit (.input x.length)
  correct := by
    intro x
    constructor
    · intro _
      rw [show CanonicalSAT (encodeCircuit (.input x.length)) =
        SATBits circuitBitEncoding (encodeCircuit (.input x.length)) from rfl,
        encoded_sat_equivalence]
      exact ⟨trivial, fun _ => true, rfl⟩
    · intro _
      exact h x

def unaryComputation {L : BitLanguage} (R : PolyNTMRealization L) (h : ∀ x,L x) :
    ReductionComputationCertificate (unarySemantic R h) where
  stateCount := 4
  machine := unaryEmitter
  blank_none := rfl
  timeBound := fun n => 2*n+4
  time_poly := ⟨4,1,fun n => by simp; omega⟩
  halts x := by
    unfold TM.HaltsWithin
    rw [emitter_run]
    rfl
  computes x := by
    rw [emitter_run]
    rfl

def unarySize {L : BitLanguage} (R : PolyNTMRealization L) (h : ∀ x,L x) :
    ReductionSizePolynomial (unarySemantic R h) where
  coefficient := 4
  exponent := 1
  length_le x := by
    simp [unarySemantic,encodeCircuit,unary_encoding]
    omega

def unaryMaterial {L : BitLanguage} (R : PolyNTMRealization L) (h : ∀ x,L x) :
    CookLevinMaterial R :=
  ⟨unarySemantic R h,unarySize R h,unaryComputation R h⟩

#print axioms emitter_run
#print axioms unaryComputation
#print axioms unaryMaterial
end MCore.Real.P02PhysicalUnaryOutput
