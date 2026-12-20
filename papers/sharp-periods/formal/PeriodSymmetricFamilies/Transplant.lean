module

public import PeriodDeligneMarkedAdmissibility
public import PeriodSplitSymmetry

@[expose] public section

/-!
# Pointwise splitting of cohomology on the original family suffices on every realized smooth stratum
-/

noncomputable section

namespace SharpPeriods.SymmetricFamilies

open Set Function AlgebraicGeometry CategoryTheory
open Schemes (Space affine principal Away)
open GeometricStrata RelativeBetti.Geometric
open DeligneFamilyMap (Family)
open DeligneMarkedModel (Eligible mixed structureOn)
open WeightRetractions (Split)
open DeligneSubquotient (Has Both)
open IntrinsicFibers (start length)
open scoped Classical AlgebraicGeometry Schemes Topology
set_option autoImplicit false
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  (A : Family K)

variable (n : ℕ) (M : A.MixedAt n)
def SplitAt := ∀ x k, Split (M x) ((M x).W k)

variable {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R] [Smooth (affine R).hom]
    (g : affine R ⟶ affine K) (u : A.supports (range g.left))

theorem realized (s : SplitAt A n M) {a l : ℕ} (v : Has (A.mixed g u n M) a l) :
    Both (A.mixed g u n M) a l := by
  refine ⟨v.1,SaitoSplit.admissible _ _ _ ?_ v.2⟩
  intro i x
  exact SplitSymmetry.descend (A.forwards g u n M x) (A.transfer g n x).surjective (s _ _)


end SharpPeriods.SymmetricFamilies
