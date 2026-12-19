module

public import PeriodCech.RegularMap
public import PeriodCech.Gluing

@[expose] public section

/-!
# Building a gluing from algebraic chart maps
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN Transport

/-- Algebraic gluing data on the real coordinates of the charts.
Regular morphisms to the parameter space can vary from one
principal open set to another. All topological conditions follow
from the fraction descriptions and the gluing identities. -/
structure RegularGluing (a m : ℕ) where
  dim : Fin m → ℕ
  domain : ∀ i, Set (RealSpace (dim i))
  relative : ∀ i, Set (domain i)
  param : ∀ i, RegularMap (domain i) (univ : Set (RealSpace a))
  total : ∀ i x, ∃ z, (param i).relation x z
  change : ∀ i j, RegularMap (domain i) (domain j)
  reflexive : ∀ i x, (change i i).relation x x
  symmetric : ∀ i j x y, (change i j).relation x y → (change j i).relation y x
  transitive : ∀ i j k x y z, (change i j).relation x y → (change j k).relation y z → (change i k).relation x z
  base : ∀ i j x y z, (change i j).relation x y → (param i).relation x z → (param j).relation y z
  pair : ∀ i j x y, (change i j).relation x y → (x ∈ relative i ↔ y ∈ relative j)

namespace RegularGluing

variable {a m : ℕ} (A : RegularGluing a m)

def slot (i : Fin m) (x : A.domain i) := (A.total i x).choose

theorem parameter (i : Fin m) (x : A.domain i) : (A.param i).relation x (A.slot i x) :=
  (A.total _ _).choose_spec

def data : Gluing a m where
  dim := A.dim
  domain := A.domain
  relative := A.relative
  param i := ⟨Subtype.val ∘ A.slot i,continuous_subtype_val.comp ((A.param i).continuous continuous_id (A.parameter i))⟩
  same i j := (A.change i j).relation
  diagonal i x y := ⟨fun h => (A.change _ _).unique (A.reflexive _ _) h,fun h => by subst y; exact A.reflexive _ _⟩
  symmetric := A.symmetric
  transitive := A.transitive
  base i j x y h := congrArg Subtype.val ((A.param j).unique
    (A.base _ _ _ _ _ h (A.parameter i x)) (A.parameter j y))
  pair := A.pair
  overlaps i j := by
    have he : {y | ∃ x, (A.change i j).relation x y} = {y | ∃ x, (A.change j i).relation y x} :=
      Set.ext (fun _ => exists_congr (fun _ => ⟨A.symmetric _ _ _ _,A.symmetric _ _ _ _⟩))
    rw [he]
    exact (A.change j i).opened
  changes i j := (A.change j i).continuous continuous_subtype_val
    (fun y => A.symmetric _ _ _ _ y.2.choose_spec)

end RegularGluing
end SharpPeriods.Cech
