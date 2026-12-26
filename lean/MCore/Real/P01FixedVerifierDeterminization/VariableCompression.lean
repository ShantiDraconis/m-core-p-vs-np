import MCore.Real.FinalProof
import MCore.Real.P01RawTotalizationProducer

namespace MCore.Real.CanonicalVariableCompression
open MCore.CircuitK1 CanonicalFinalProof CanonicalCircuitBits

def vars : Circuit → List Nat
  | .input i => [i]
  | .const _ => []
  | .not c => vars c
  | .and a b => vars a ++ vars b
  | .or a b => vars a ++ vars b

def rename (f : Nat → Nat) : Circuit → Circuit
  | .input i => .input (f i)
  | .const b => .const b
  | .not c => .not (rename f c)
  | .and a b => .and (rename f a) (rename f b)
  | .or a b => .or (rename f a) (rename f b)

def compress (φ : Circuit) : Circuit := rename (fun i => (vars φ).idxOf i) φ

theorem vars_length_le (φ : Circuit) : (vars φ).length ≤ size φ := by
  induction φ <;> simp [vars,size, *] <;> omega

theorem idx_found (xs : List Nat) (i : Nat) (h : i ∈ xs) :
    xs[xs.idxOf i]? = some i := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : a = i
    · subst a; simp [List.idxOf_cons]
    · have hx : i ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm ha)
      have hbe : (a == i) = false := by exact beq_eq_false_iff_ne.mpr ha
      simp [List.idxOf_cons,hbe,ih hx]

theorem idx_lt (xs : List Nat) (i : Nat) (h : i ∈ xs) :
    xs.idxOf i < xs.length := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases ha : a = i
    · subst a; simp [List.idxOf_cons]
    · have hx : i ∈ xs := (List.mem_cons.mp h).resolve_left (Ne.symm ha)
      have hbe : (a == i) = false := by exact beq_eq_false_iff_ne.mpr ha
      simp [List.idxOf_cons,hbe,ih hx]

theorem rename_clause (f : Nat → Nat) (φ : Circuit) :
    IsClause (rename f φ) ↔ IsClause φ := by
  induction φ with
  | input i => rfl
  | const b => cases b <;> rfl
  | not φ _ => cases φ <;> rfl
  | and a b _ _ => rfl
  | or a b ha hb => simp [rename,IsClause,ha,hb]

theorem rename_cnf (f : Nat → Nat) (φ : Circuit) :
    IsCNF (rename f φ) ↔ IsCNF φ := by
  induction φ with
  | input i => rfl
  | const b => cases b <;> rfl
  | not φ _ => cases φ <;> rfl
  | and a b ha hb => simp [rename,IsCNF,ha,hb]
  | or a b _ _ => exact rename_clause f (.or a b)

theorem eval_rename (f : Nat → Nat) (τ : Assignment) (φ : Circuit) :
    evalCircuit τ (rename f φ) = evalCircuit (fun i => τ (f i)) φ := by
  induction φ <;> simp [rename,evalCircuit, *]

theorem eval_agree (φ : Circuit) (σ τ : Assignment)
    (h : ∀ i ∈ vars φ, σ i = τ i) :
    evalCircuit σ φ = evalCircuit τ φ := by
  induction φ with
  | input i => exact h i (by simp [vars])
  | const b => rfl
  | not φ ih => simp [evalCircuit, ih (by simpa [vars] using h)]
  | and a b ha hb =>
    simp only [evalCircuit]
    rw [ha (fun i hi => h i (by simp [vars,hi])),hb (fun i hi => h i (by simp [vars,hi]))]
  | or a b ha hb =>
    simp only [evalCircuit]
    rw [ha (fun i hi => h i (by simp [vars,hi])),hb (fun i hi => h i (by simp [vars,hi]))]

theorem compress_sat (φ : Circuit) : SATLanguage (compress φ) ↔ SATLanguage φ := by
  unfold compress SATLanguage
  rw [rename_cnf]
  constructor
  · rintro ⟨hc,τ,hτ⟩
    refine ⟨hc,fun i => τ ((vars φ).idxOf i),?_⟩
    rw [← eval_rename]
    exact hτ
  · rintro ⟨hc,σ,hσ⟩
    let τ : Assignment := fun j => σ (((vars φ)[j]?).getD 0)
    refine ⟨hc,τ,?_⟩
    rw [eval_rename]
    rw [←hσ]
    apply eval_agree
    intro i hi
    simp [τ,idx_found (vars φ) i hi]

theorem encNat_len (i : Nat) : (encodeNat i).length = i+1 := by
  induction i <;> simp [encodeNat, *]

theorem renamed_length (φ : Circuit) (f : Nat → Nat) (m : Nat)
    (h : ∀ i ∈ vars φ, f i ≤ m) :
    (encodeCircuit (rename f φ)).length ≤ (m+4)*size φ := by
  induction φ with
  | input i =>
    have hf := h i (by simp [vars])
    simp [rename,encodeCircuit,encNat_len,size]
    omega
  | const b => cases b <;> simp [rename,encodeCircuit,size] <;> omega
  | not φ ih =>
    have hh := ih (by simpa [vars] using h)
    simp [rename,encodeCircuit,size,Nat.mul_add]
    omega
  | and a b ha hb =>
    have h1 := ha (fun i hi => h i (by simp [vars,hi]))
    have h2 := hb (fun i hi => h i (by simp [vars,hi]))
    simp [rename,encodeCircuit,size,Nat.mul_add]
    omega
  | or a b ha hb =>
    have h1 := ha (fun i hi => h i (by simp [vars,hi]))
    have h2 := hb (fun i hi => h i (by simp [vars,hi]))
    simp [rename,encodeCircuit,size,Nat.mul_add]
    omega

theorem compressed_length (φ : Circuit) :
    (encodeCircuit (compress φ)).length ≤ (size φ+4)*size φ := by
  apply renamed_length
  intro i hi
  exact Nat.le_trans (Nat.le_of_lt (idx_lt _ _ hi)) (vars_length_le _)

#print axioms compress_sat
#print axioms compressed_length
end MCore.Real.CanonicalVariableCompression
