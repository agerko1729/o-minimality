module

public import PeriodIsotrivialCurves.Transition

@[expose] public section

/-!
# Intrinsic mixed structures of the geometric smooth strata
-/

noncomputable section

namespace SharpPeriods.IsotrivialCurves

open Set Function CategoryTheory AlgebraicGeometry
open Schemes (Space Point along origin pull pr₁ pr₂ pullMap join fiber)
open IntrinsicFibers (Product condition Good start length System)
open GeometricPeriods (Pair)
open OrderedMarks (Splitting)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable {X L S T Z : Space} {n : ℕ}

open Schemes (actual fiberMap pointIso geometric)
open IntrinsicFibers (Canonical Coh)
open DeligneStrata (Structure induced)
open Schemes (affine specMap)
open DeligneFamilies (PureAt)
open DeligneProjectiveVariation (P M)
open RelativeBetti.Geometric (Supports)
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  [LocallyOfFiniteType L.hom] [CompactSpace L.left] (p : L ⟶ affine K) (i : Z ⟶ L)
  [IsClosedImmersion i.left] [PureAt p i] [IsFinite (i ≫ p).left]
  (k : ℕ) {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R] [Smooth (affine R).hom]
  (g : affine R ⟶ affine K) (u : Supports p i (range g.left))
open DeligneImages (same)
theorem canonical : System (P p i k g u) (M p i k g u) := by
  intro x
  let t := DeligneRealizations.original g x
  let e : along g x=specMap t := (same (DeligneRealizations.equality g) x).symm
  have a : Canonical (X:=fiber p (specMap t)) (A:=marksAt p i (specMap t)) (k:=k)
      (DeligneStrata.oldM p i k g x) := by
    let f := DeligneFiberModels.mark p i t
    have j := DelignePureAbsolute.identifies f (DeligneProjectiveVariation.finite p i t) k
    change Canonical (DelignePairs.mixed f k)
    rw [←j]
    exact IntrinsicFibers.ordinary _ _
  exact back p i k g x e a (DeligneProjectiveVariation.identifies p i k g u x)


end SharpPeriods.IsotrivialCurves
