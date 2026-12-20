module

public import PeriodIsotrivialCurves.Stratum
public import PeriodIsotrivialCurves.Variable

@[expose] public section

/-!
# Both tests for every realized stratum with a trivialized ambient curve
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
omit [PureAt p i] [Algebra.Smooth ℂ R] in
theorem finiteOn : IsFinite ((P p i k g u).i ≫ (P p i k g u).p).left := by
  change IsFinite (pullMap p g i ≫ pr₂ p g).left
  rw [Schemes.pullMap_snd]
  exact inferInstanceAs (IsFinite (Limits.pullback.snd (i ≫ p).left g.left))

variable [Etale (i ≫ p).left]
omit [PureAt p i] [Algebra.Smooth ℂ R] [IsFinite (i ≫ p).left] in
theorem etaleOn : Etale ((P p i k g u).i ≫ (P p i k g u).p).left := by
  change Etale (pullMap p g i ≫ pr₂ p g).left
  rw [Schemes.pullMap_snd]
  exact inferInstanceAs (Etale (Limits.pullback.snd (i ≫ p).left g.left))

theorem first [PureIntrinsic.Projective X] [IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
    (d : Product (pr₂ p g) X) (s : DeligneSystems.Realized (M p i 1 g u) 0 2) :
    DeligneSystems.Admissible (M p i 1 g u) 0 2 := by
  have := finiteOn p i 1 g u
  have := etaleOn p i 1 g u
  exact product (P p i 1 g u) d (canonical p i 1 g u) s


end SharpPeriods.IsotrivialCurves
