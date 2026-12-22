import MCore.Research.ClosureCalculus
import MCore.Research.QuantitativeClosure

namespace MCore.Research.SevenFrontiers

open ClosureCalculus

inductive Problem where
  | riemann | pvsnp | navierStokes | yangMills | hodge | bsd | beal
  deriving DecidableEq, Repr

structure Route where
  target : Prop
  residual : Prop
  bridge : residual → target

def closeRoute (r : Route) (h : r.residual) : r.target := r.bridge h

def evaluate (r : Route) (e : Evidence r.residual) : Evidence r.target :=
  transport r.bridge e

theorem evaluate_sound (r : Route) (e : Evidence r.residual)
    (h : certified (evaluate r e) = true) : r.target :=
  sound (evaluate r e) h

def explore (_ : Problem) : Bool := true

theorem independent (p q : Problem) : explore p = explore q := rfl

structure Portfolio where
  routes : Problem → Route

def Portfolio.closeAll (p : Portfolio)
    (h : ∀ k, (p.routes k).residual) : ∀ k, (p.routes k).target :=
  fun k => closeRoute (p.routes k) (h k)

#print axioms MCore.Research.SevenFrontiers.evaluate_sound
#print axioms MCore.Research.SevenFrontiers.Portfolio.closeAll

end MCore.Research.SevenFrontiers
