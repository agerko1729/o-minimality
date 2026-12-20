module

public import PeriodSpecializationModules.Change
public import PeriodSpecialization.Weights

@[expose] public section

/-!
# The normal Euler operator of a differential module
-/

namespace SharpPeriods.SpecializationModules

open FormalConnection SharpPeriods.Lattice SpecializationEtale

set_option autoImplicit false

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] (P : Differential A)
  (g : A) (d : Derivation ℂ A A) (hd : d g = 1)

namespace Differential

def euler : EulerOp A P.sections where
  t := g
  constants := (algebraMap ℂ A).comp (Rat.castHom ℂ)
  op := g • P.connection.apply d
  linear a x := by
    change g • P.connection.apply d (algebraMap ℂ A (a:ℂ) • x) = algebraMap ℂ A (a:ℂ) • g • P.connection.apply d x
    rw [P.connection.constant,smul_comm]
  shift x := by
    change g • P.connection.apply d (g • x) = g • x + g • g • P.connection.apply d x
    rw [P.connection.leibniz,hd,one_smul,smul_add]

def normal : Specialization.Normal (P.euler g d hd) where
  deriv := P.connection.apply d
  bracket x := by
    change P.connection.apply d (g • x) = x + g • P.connection.apply d x
    rw [P.connection.leibniz,hd,one_smul]
  euler _ := rfl

end Differential

/-- Graph specialization at a smooth principal divisor. Includes
compatibility with the order and weight filtrations and the ambient
operators tangent to the equation. -/
structure Specializable where
  graph : Specialization.Graph (P.euler g d hd)
  normal : graph.D = P.normal g d hd
  below : SpecializationSmooth.Steps graph.V
  weights : Specialization.Weights (Specialization.Jets.target g) (Specialization.Jets.order graph.H) graph.V
  tangent : ∀ v : Derivation ℂ A A, v g = 0 → SpecializationSmooth.Tangential graph (P.connection.apply v)

namespace Specializable
variable {P g d hd} (V : Specializable P g d hd)

theorem strict : V.graph.Admissible := V.graph.mixed V.weights

theorem top [Module.Finite A P.sections] : V.graph.source 1 = ⊤ :=
  SpecializationSmooth.source_top V.graph V.strict V.below

end Specializable

end
end SharpPeriods.SpecializationModules
