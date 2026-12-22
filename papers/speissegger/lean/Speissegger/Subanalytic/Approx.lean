module

public import Speissegger.Subanalytic.Approx.Closure

/-!
# Extension of a local algebra by an approximable scalar

Every function in the extended algebra is a base multiplier
times a unit analytic in finitely many convergent base features
and a bounded affine coordinate of the new variable.
-/

@[expose] public section
noncomputable section
open Set Filter Function Topology
namespace Speissegger.Subanalytic

variable {X : Type} {p : Place X} {K : Algebra p} {v f g : X → ℝ}


namespace Approximable
open Approx

def extend (h : Approximable K v) : Algebra p where
  mem := Represented K v
  congr := Represented.congr
  const a := Represented.base h (K.const a)
  add := Represented.add h
  mul := Represented.mul h
  div := Represented.div h
  power := Represented.power
  comp := Represented.comp h
  positive := Represented.positive
  zero := Represented.zero

theorem algebra (h : Approximable K v) :
    ∃ J : Algebra p, (∀ f, K.mem f → J.mem f) ∧ J.mem v ∧
      ∀ f, J.mem f → Nonempty (Approx.Data K v f) :=
  ⟨h.extend,fun _ => Represented.base h,Represented.variable_of h,fun _ hf => hf⟩

end Approximable
end Speissegger.Subanalytic
