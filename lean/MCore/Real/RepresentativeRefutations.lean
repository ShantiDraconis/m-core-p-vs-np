import MCore.Real.P02CompilerHaltingCounterexample

namespace MCore.Real.RepresentativeRefutations

/-- Exact refutation of the common parameter in registry rows 665 and 676.
    The producer uses the concrete barrierCandidate and the halting theorem;
    no separation assumption is introduced. -/
theorem rep665_refuted :
    ¬ P02EffectiveCompilerConstruction.UniformCompilerValueComputable :=
  P02CompilerHaltingCounterexample.uniformCompilerValueComputable_false

/-- Independently transport the refutation through the exact compiler
    equivalence. This refutes this producer, not P versus NP. -/
theorem exact_compiler_refuted :
    ¬ P02ExactCompilerSemantics.UniformExactCompilerSemantics :=
  fun h => rep665_refuted
    (P02EffectiveCompilerConstruction.uniformExact_iff_compilerValueComputable.mp h)

#print axioms MCore.Real.RepresentativeRefutations.rep665_refuted
#print axioms MCore.Real.RepresentativeRefutations.exact_compiler_refuted

end MCore.Real.RepresentativeRefutations
