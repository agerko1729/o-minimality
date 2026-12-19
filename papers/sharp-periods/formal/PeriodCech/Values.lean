module

public import PeriodCech.Travel
public import PeriodCech.Functional
public import PeriodCycles.Continuation
public import PeriodDiagram.Branch

@[expose] public section

/-!
# The ordinary relative period induced by a Čech functional
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN Transport

variable {a b : ℕ} {X : Type} [TopologicalSpace X]

/-- A linear fiberwise pairing on a finite Čech diagram.
The ordinary pairing is constructed from this data. -/
structure Values (a : ℕ) (X : Type) [TopologicalSpace X] where
  bundle : Bundle (RealSpace a) X
  used : Set (RealSpace a)
  count : ℕ
  family : Family bundle used count
  diagram : Diagram.Bundle (shape count) (RealSpace a)
  realization : family.Realization diagram
  dimension : ℕ
  value : ∀ t, (diagram.fiber t).H dimension → ℂ
  linear : ∀ t ∈ used, Cover.Atlas.Linear dimension (value t)

namespace Values

variable (V : Values a X)

def total : Diagram.Pairing a where
  shape := shape V.count
  bundle := V.diagram
  dimension := V.dimension
  value := V.value

def ordinaryOn (t : RealSpace a) (ht : t ∈ V.used) :
    (singular V.dimension).obj (V.bundle.fiber t) →ₗ[ℂ] ℂ :=
  ((V.realization.fiber ht).descends V.dimension (V.value t) (V.linear t ht)).choose

def ordinaryValue (t : RealSpace a) : (singular V.dimension).obj (V.bundle.fiber t) →ₗ[ℂ] ℂ :=
  if ht : t ∈ V.used then V.ordinaryOn t ht else 0

def ordinary : Pairing a X where
  bundle := V.bundle
  dimension := V.dimension
  value := V.ordinaryValue

variable {t : RealSpace a} (ht : t ∈ V.used)

def equiv : (V.diagram.fiber t).H V.dimension ≃ (singular V.dimension).obj (V.bundle.fiber t) :=
  V.realization.equiv V.dimension ht

theorem agrees (c : (V.diagram.fiber t).H V.dimension) :
    V.ordinary.value t (V.equiv ht c) = V.total.value t c := by
  change V.ordinaryValue t _ = _
  rw [ordinaryValue,dite_eq_left ht]
  exact ((V.realization.fiber ht).descends V.dimension (V.value t) (V.linear t ht)).choose_spec.1 c

theorem agrees_symm (c : (singular V.dimension).obj (V.bundle.fiber t)) :
    V.total.value t ((V.equiv ht).symm c) = V.ordinary.value t c := by
  rw [← V.agrees ht,Equiv.apply_symm_apply]

theorem unique (L : (singular V.dimension).obj (V.bundle.fiber t) →ₗ[ℂ] ℂ)
    (h : ∀ c, L (V.equiv ht c) = V.total.value t c) : L = V.ordinary.value t := by
  ext x
  obtain ⟨y,rfl⟩ := (V.equiv ht).surjective x
  exact (h _).trans (V.agrees ht y).symm

end Values
end SharpPeriods.Cech
