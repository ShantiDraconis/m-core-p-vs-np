import MCore.Real.P02OpenClosedDuality
namespace MCore.Real.P02OpenClosedRefutation
open P02OpenClosedDuality
theorem row2096_refuted : ¬ (OpenMath ↔ ClosedMath) :=
  open_closed_identification_is_inconsistent
#print axioms row2096_refuted
end MCore.Real.P02OpenClosedRefutation
