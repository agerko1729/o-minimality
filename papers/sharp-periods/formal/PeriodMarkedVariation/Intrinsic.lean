module

public import PeriodMarkedVariation.System

@[expose] public section

/-!
# Intrinsic descriptions by absolute cycles and logarithmic forms
-/

noncomputable section

namespace SharpPeriods.MarkedVariation

open Set Function CategoryTheory AlgebraicGeometry DeligneKummer
open MarkedScheme
open Schemes (affine Point Character affineHomeo specMap)
open scoped Classical Schemes AffineRings Topology
set_option autoImplicit false

variable {B : Type} [CommRing B] [Algebra ℂ B] {n m : ℕ} {P : Poles B n} (M : Marks P m)
variable [Smooth (affine B).hom]


open DeligneLineHodge (W₀ F₁)
variable (x : Pt B)

theorem filters (i : ℤ) :
    ((DeligneLineHodge.mixed ((model M).distinct x)).W i).map (read M x).toLinearMap=(mixed M x 0).W i ∧
    ((DeligneLineHodge.mixed ((model M).distinct x)).F i).map (read M x).toLinearMap=(mixed M x 0).F i := by
  have e : (⊤ : Submodule ℂ ((model M).V x)).map (read M x).toLinearMap=⊤ := by
    rw [Submodule.map_top,LinearMap.range_eq_top.mpr (read M x).surjective]
  constructor
  · change (DeligneTate.weight (W₀ ((model M).distinct x)) i).map _=DeligneTate.weight (bottom M x) i
    unfold DeligneTate.weight
    split_ifs
    · exact Submodule.map_bot _
    · rfl
    exact e
  rw [hodge]
  change (DeligneTate.flag (F₁ ((model M).distinct x)) i).map _=DeligneTate.flag (upper M x) i
  unfold DeligneTate.flag
  split_ifs
  · exact e
  · rfl
  exact Submodule.map_bot _

theorem loops (v : V M x) : v∈bottom M x ↔
    ∀ p : PathCocycles.Arc (MarkedLine.Line ((model M).a x)), ∀ hp : p 1=p 0,
      ((read M x).symm v) (DeligneLineHodge.cycle (b:=(model M).b x) p hp)=0 := by
  rw [bottom,Submodule.mem_map_equiv]
  exact DeligneLineHodge.loops _ _

def unit (v : (P.map (atPt x).toRingHom).Ringˣ) : V M x :=
  read M x (DeligneLineHodge.period (fiber M x) v)

theorem logarithms : upper M x=Submodule.span ℂ (range (unit M x)) := by
  let f : (P.map (atPt x).toRingHom).Ringˣ → (model M).V x := DeligneLineHodge.period (fiber M x)
  have h : MarkedWeights.top (model M) x=Submodule.span ℂ (range f) :=
    DeligneLineHodge.units (fiber M x)
  rw [upper,h,Submodule.map_span,← Set.range_comp]
  rfl


end SharpPeriods.MarkedVariation
