module

public import PeriodBoundaryMaps.Base
public import PeriodMixedInverseImage.Theorem
public import PeriodMixedLanguage.Recover

@[expose] public section

/-!
# Smooth mixed inverse images, descent and boundary compatibility
-/

namespace SharpPeriods.BoundaryMaps

open Set Function Filter Topology Matrix CategoryTheory AlgebraicGeometry GeometricPeriods

set_option autoImplicit false

noncomputable section

/-!
## Constructing the admissible mixed inverse image
-/

section d29pull

open scoped Classical AlgebraicGeometry Schemes
open BoundaryInvariance
open Hodge (CoverFrame upper Vec)
open MixedInverseImage (base)
open HodgeWeights (Flag)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{P:Pair Y}{Q:Pair X}
  {i:X⟶Y}(C:GeometricComparison.Compatible P Q i)
open RelativeBetti.DiscMonodromy
open RelativeBetti.Monodromy (punctured)
open AlgebraicBundle (Op FieldPoint)
open CurveTest.DiscGerm (K)
open scoped CurveTest CurveTest.DiscGerm
open BoundaryNearby (GoodN GoodF)
variable {d s:ℤ}{D:PerversePeriods.Realization P d}{E:PerversePeriods.Realization Q s}
    {l:ℕ}{k:ℕ→ℤ}{T:MixedFlags.System P l k}{S:MixedFlags.System Q l k}
    (hd:MixedFlags.Accepted T D)(hg:MixedFlags.Accepted S E)(hw:Matches C T S)

open MixedInverseImage (Corresponds Rational)
open PerverseMorphisms (Flags)
open MixedLanguage (extract)
open MixedComparison (flags)
variable (E)
include hd in
theorem pull (hr:Rational C) :
    ∃A:Flags E l k,Matches C T (extract E A) ∧ MixedFlags.Accepted (extract E A) E ∧
      (BoundaryMixed.Both T D → BoundaryMixed.Both (extract E A) E) := by
  let B:=MixedFlags.moduleFlags T D hd
  obtain ⟨_,⟨_,g,_⟩,_⟩ := MixedInverseImage.comparison C D.image E.image D.regular E.regular
  obtain ⟨Z,hZ,_,p,hp,_⟩ := (g B.steps).2 B.graded
  have hz : MixedStrictness.Indexed E.image Z k :=
    ⟨T.increasing,fun j=>by rw [MixedStrictness.weightOf,hZ.shift];exact B.indexed.2 j⟩
  let A:Flags E l k:=⟨B.depth,Z,p,hp.2.1 hr B.rational,hz⟩
  have he : Matches C T (extract E A) := by
    have hh : extract D B=T := MixedLanguage.recover T D hd
    rw [←hh]
    exact ⟨fun p x=>hZ.G p x,fun j x=>hZ.W j x⟩
  exact ⟨A,he,MixedLanguage.accept E A,ascends C hd (MixedLanguage.accept E A) he⟩

end d29pull

/-!
## Smooth mixed inverse images, descent and boundary compatibility
-/

section d29cert

open scoped Classical AlgebraicGeometry Schemes
open BoundaryInvariance
open Hodge (CoverFrame upper Vec)
open MixedInverseImage (base)
open HodgeWeights (Flag)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{P:Pair Y}{Q:Pair X}
  {i:X⟶Y}(C:GeometricComparison.Compatible P Q i)
open RelativeBetti.DiscMonodromy
open RelativeBetti.Monodromy (punctured)
open AlgebraicBundle (Op FieldPoint)
open CurveTest.DiscGerm (K)
open scoped CurveTest CurveTest.DiscGerm
open BoundaryNearby (GoodN GoodF)
variable {d s:ℤ}{D:PerversePeriods.Realization P d}{E:PerversePeriods.Realization Q s}
    {l:ℕ}{k:ℕ→ℤ}{T:MixedFlags.System P l k}{S:MixedFlags.System Q l k}
    (hd:MixedFlags.Accepted T D)(hg:MixedFlags.Accepted S E)(hw:Matches C T S)

open BoundaryMixed (Both MeromorphicTest)
open BoundaryOverlap (Weights)
def Claims : Prop :=
  ∀(Y:Schemes.Space)[Smooth Y.hom](P:Pair Y)(d:ℤ)(D:PerversePeriods.Realization P d)
    (l:ℕ)(k:ℕ→ℤ)(T:MixedFlags.System P l k),MixedFlags.Accepted T D →
    (∀(U:Set (Source T))(V:Set Y.left),IsOpen V → Dense V →
      (∀x∈V,∃A∈U,x∈range A.map.left) → Result T D U) ∧
    ∀(X:Schemes.Space)[Smooth X.hom](i:X⟶Y)(Q:Pair X)(C:GeometricComparison.Compatible P Q i)
    (s:ℤ)(E:PerversePeriods.Realization Q s),
      (MixedInverseImage.Rational C → ∃A:PerverseMorphisms.Flags E l k,
        Matches C T (MixedLanguage.extract E A) ∧ MixedFlags.Accepted (MixedLanguage.extract E A) E ∧
        (Both T D → Both (MixedLanguage.extract E A) E)) ∧
    ∀S:MixedFlags.System Q l k,MixedFlags.Accepted S E → Matches C T S →
      (∀(b:ℝ)(f:C(punctured b,Schemes.Point X)),Meromorphic f →
        Meromorphic ((points i).comp f) ∧
        (BoundaryMixed.C1 S E f ↔ BoundaryMixed.C1 T D ((points i).comp f)) ∧
        (BoundaryMixed.C2 S f ↔ BoundaryMixed.C2 T ((points i).comp f))) ∧
      (Both T D → Both S E) ∧
      ([LocallyOfFiniteType i.left] → Dense (interior (range i.left)) →
        (MeromorphicTest T D ↔ MeromorphicTest S E) ∧ (Weights T ↔ Weights S) ∧ (Both T D ↔ Both S E)) ∧
      ∀(c:ℝ)(u:Frame E c)(v:Frame D c),Relates (i:=i) u v →
        ∃!a:Iso u v,Connects C u v a ∧ ∀(e:ℕ)(he:0<e)(U:u.Chart he {0})(V:v.Chart he {0}),
          (∀x,a (U.B.vecMulLinear x)=V.B.vecMulLinear (a x)) ∧
          (∀p,act a (u.Limit U (S.G p))=v.Limit V (T.G p)) ∧
          (∀j,act a (u.Limit U (S.W j))=v.Limit V (T.W j)) ∧
          ∀M,Relative u S U M ↔ Relative v T V (act a ∘ M)

theorem verified : Claims := by
  intro _ _ _ _ _ _ _ T hd
  refine ⟨criterion hd,fun _ _ _ _ C _ E=>⟨pull C E hd,fun S hg hw=>?_⟩⟩
  refine ⟨fun _=>disc C hd hg hw,ascends C hd hg hw,fun hv=>descends C hd hg hw hv,fun _ u v he=>?_⟩
  obtain ⟨a,h,h'⟩ := identify C u v he
  refine ⟨a,⟨h,fun _ _ U V=>?_⟩,fun b hb=>h' b hb.1⟩
  exact ⟨residue C u v U V h BoundaryLattice.zero_separate,
    fun p=>central C u v U V h BoundaryLattice.zero_separate (hw.1 p) (hd.filtered.step p) (hg.filtered.step p),
    fun i=>central C u v U V h BoundaryLattice.zero_separate (hw.2 i) (BoundaryMixed.weight T hd i) (BoundaryMixed.weight S hg i),
    (compare C u v h T S hd hg hw U V).2⟩

end d29cert

end
end SharpPeriods.BoundaryMaps
