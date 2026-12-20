module

public import PeriodIsotrivialCurves.Stratify

@[expose] public section

/-!
# Boundary admissibility of isotrivial smooth projective curves with unordered markings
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


structure Claims : Prop where
  product : ∀ {S : Space} [Smooth S.hom] (P : Pair S) [IsFinite (P.i ≫ P.p).left] [Etale (P.i ≫ P.p).left],
    Fixed P.p → ∀ n,(∀x,(OrderedMarks.Fiber (P.i ≫ P.p) x).ncard=n) → Good P
  dense : ∀ {S : Space} [Smooth S.hom] (P : Pair S) [IsFinite (P.i ≫ P.p).left] [Etale (P.i ≫ P.p).left]
    {M : DeligneStrata.Structure P},System P M → Generic P.p →
    DeligneSystems.Realized M (start P.degree) (length P.degree) →
    DeligneSystems.Admissible M (start P.degree) (length P.degree)
  stratified : ∀ {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] {L Z : Space}
    [LocallyOfFiniteType L.hom] [CompactSpace L.left] (p : L ⟶ Schemes.affine K) (i : Z ⟶ L)
    [IsClosedImmersion i.left] [IsFinite (i ≫ p).left] [Etale (i ≫ p).left] [IsSeparated p.left]
    [SmoothOfRelativeDimension 1 p.left], Local p → ∀ k,Conclusion p i k

theorem verified : Claims := ⟨fun P _ _ ⟨_,_,_,_,⟨d⟩⟩ _ h => constant P d h,@generic,
  fun p i _ _ _ _ _ e k => strata p i k e⟩


end SharpPeriods.IsotrivialCurves
