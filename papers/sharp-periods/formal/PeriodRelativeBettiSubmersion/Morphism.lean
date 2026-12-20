module

public import PeriodRelativeBettiSubmersion.Real
public import PeriodRelativeBettiSubmersion.Affine

@[expose] public section

/-!
# Cohomological descent for the Čech nerve of a complex scheme morphism
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Set Function Topology CategoryTheory AlgebraicGeometry
open scoped AffineRings Schemes
open Schemes Hypercover RealCharts

variable {X Y : Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
  [LocallyOfFiniteType Y.hom] [CompactSpace Y.left]
  (f : X ⟶ Y) (h : Lifts (along f))

include h in
theorem coverChart (C : Chart Y) : Nonempty (Refinement (incidence f) (chart C)) := by
  obtain ⟨U,hU,D,g,v,he,hv⟩ := affineLifts f h C
  let _ := hU
  let A := frame C
  let B := frame D
  let p : C(B.locus ⊥,A.locus ⊥) := ⟨(points A).symm ∘ along v ∘ points B,
    (points A).symm.continuous.comp ((continuous_along v).comp (points B).continuous)⟩
  refine ⟨{
    dim := B.dim
    K := B.locus ⊥
    closed := closed B
    tame := B.described ⊥
    f := ⟨along g ∘ points B,(continuous_along g).comp (points B).continuous⟩
    p := p
    natural := ?_
    polynomial := ⟨A.pre B (algebraMapOf v),A.pre_poly B _,coordinates A B v⟩
    lifts := (homeolifts (points A).symm).comp (hv.comp (homeolifts (points B))) }⟩
  intro z
  change points A ((points A).symm (points B z ≫ v)) ≫ C.enter = (points B z ≫ g) ≫ f
  rw [Homeomorph.apply_symm_apply,Category.assoc,Category.assoc,he]

/-- No properness, smoothness or separation assumption is imposed.
Levels are the actual point spaces of the Čech nerve, including
the target in degree zero. -/
theorem cech (h : Lifts (along f)) : (nerve (incidence f)).Exact := by
  apply affineCriterion
  intro y
  let C := Chart.above (origin y)
  refine ⟨chart C,?_,charted C f,coverChart f h C⟩
  rw [RealCharts.image,C.image]
  exact Chart.above_mem _

namespace Submersion

def Claims : Prop := ∀ {X Y : Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] (f : X ⟶ Y), Lifts (along f) →
    (nerve (incidence f)).rows.augment.Quasi

theorem verified : Claims := fun f h => (nerve (incidence f)).rows.quasi (cech f h)

end Submersion

end SharpPeriods.Hyperdescent
