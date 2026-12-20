module

public import PeriodIsotrivialCurves.Dense
public import PeriodIsotrivialCurves.Trivial

@[expose] public section

/-!
# Both boundary tests for the intrinsic variations on smooth strata of locally trivial curve families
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

open Schemes (affine specMap)
open DeligneFamilies (PureAt)
open DeligneProjectiveVariation (P M)
open RelativeBetti.Geometric (Supports)
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  [LocallyOfFiniteType L.hom] [CompactSpace L.left] (p : L ⟶ affine K) (i : Z ⟶ L)
  [IsClosedImmersion i.left] [PureAt p i] [IsFinite (i ≫ p).left]
  (k : ℕ) {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R] [Smooth (affine R).hom]
  (g : affine R ⟶ affine K) (u : Supports p i (range g.left))
variable [Etale (i ≫ p).left]
theorem firstGeneric (d : Generic (pr₂ p g)) (s : DeligneSystems.Realized (M p i 1 g u) 0 2) :
    DeligneSystems.Admissible (M p i 1 g u) 0 2 := by
  have := finiteOn p i 1 g u
  have := etaleOn p i 1 g u
  exact generic (P p i 1 g u) (canonical p i 1 g u) d s

theorem firstLocal (d : Local p) (s : DeligneSystems.Realized (M p i 1 g u) 0 2) :
    DeligneSystems.Admissible (M p i 1 g u) 0 2 :=
  firstGeneric p i g u (d.pull g).generic s

def Systems := ∀ j ≤ k, DeligneStrata.Variation (M p i j g u) ∧
  System (P p i j g u) (M p i j g u) ∧ DeligneSystems.Admissible (M p i j g u) (start j) (length j)

theorem all (d : Generic (pr₂ p g)) (s : DeligneProjectiveVariation.Systems p i k g u) :
    Systems p i k g u := by
  intro j v
  refine ⟨s.variation j v,canonical p i j g u,?_⟩
  by_cases h : j=1
  · subst j;exact firstGeneric p i g u d (s.first v)
  simpa only [start,length,ite_eq_right h] using s.other j v h


end SharpPeriods.IsotrivialCurves
