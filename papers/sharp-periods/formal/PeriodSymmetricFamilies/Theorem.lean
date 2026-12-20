module

public import PeriodSymmetricFamilies.Partition

@[expose] public section

/-!
# Both boundary tests for families with independent fiberwise symmetries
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


open DeligneProjectiveCurves (Curves)
open DeligneMarkedAdmissibility (Uniform Solved Resolved)
open DeligneFamilyModel (Presentation)

structure Claims : Prop where
  mixed : ∀ {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    (A : Family K) (k : ℕ) [Eligible A] [IsSeparated A.p.left] [Smooth A.p.left],
    SplitAt A 1 (mixed A 1) → Uniform A (mixed A) k
  curves : ∀ {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    (A : Family K) (k : ℕ) [IsSeparated A.p.left] [SmoothOfRelativeDimension 1 A.p.left],
    Curves A.p → (∀ x,(A.mark x).Finite) → Covers A → Solved A k
  modification : ∀ {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {A B : Family K} (k : ℕ) [IsSeparated A.p.left] (T : Presentation A B)
    [IsSeparated B.p.left] [SmoothOfRelativeDimension 1 B.p.left], Curves B.p → Covers B → Resolved k T

theorem verified : Claims := ⟨fun A k _ _ _ => uniform A k (DeligneReducedSystems.stratify A k),
  @curves,fun k _ T _ _ => singular k T⟩


end SharpPeriods.SymmetricFamilies
