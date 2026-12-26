import MCore.Real.P02BoundedComputationEncoding
namespace MCore.Real.BoundedLengthFirewall
open CircuitK1 CanonicalFinalProof CanonicalCircuitBits P02BoundedComputationEncoding

theorem cnfClauses_le_size (f : CNF) : f.length ≤ CircuitK1.size (cnfCircuit f) := by
  induction f with
  | nil => simp [cnfCircuit, CircuitK1.size]
  | cons c cs ih =>
    simp only [List.length_cons, cnfCircuit, CircuitK1.size]
    omega

theorem sum_map_three (l : List Nat) : (l.map (fun _ => 3)).sum = 3 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.mul_succ, Nat.add_comm]

theorem leftPart_length (M : PolyDTMCandidate) (x : BitString) (t : Nat) :
    ((List.range (radius x t)).flatMap fun i =>
      setLeftCell [] M x t 0 i ((inputTape x).left.getD i M.machine.blank)).length
       = 3 * radius x t := by
  simp [List.length_flatMap, setLeftCell, setSymbolClauses, alphabet, sum_map_three]

theorem input_lt_tableau_length (M : PolyDTMCandidate) (x : BitString) (t : Nat) :
    x.length < (boundedExecTableauCNF M x t).length := by
  have h := leftPart_length M x t
  unfold boundedExecTableauCNF initialCNF
  simp only [List.length_append]
  rw [h]
  unfold radius
  omega

theorem boundedExecBits_strict_growth (M : PolyDTMCandidate) (x : BitString) (t : Nat) :
    x.length < (boundedExecBits M x t).length := by
  exact Nat.lt_of_lt_of_le (input_lt_tableau_length M x t)
    (Nat.le_trans (cnfClauses_le_size (boundedExecTableauCNF M x t))
      (size_le_encodeCircuit_length (boundedExecCircuit M x t)))

theorem no_boundedExecBits_fixed (M : PolyDTMCandidate) (x : BitString) (t : Nat) :
    x ≠ boundedExecBits M x t := by
  intro h
  have hh := congrArg List.length h
  exact (Nat.ne_of_lt (boundedExecBits_strict_growth M x t)) hh

#print axioms cnfClauses_le_size
#print axioms leftPart_length
#print axioms input_lt_tableau_length
#print axioms boundedExecBits_strict_growth
#print axioms no_boundedExecBits_fixed
end MCore.Real.BoundedLengthFirewall
