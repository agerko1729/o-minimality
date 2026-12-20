module

public import PeriodDeligneCurveBase

@[expose] public section

/-! # Compatibility with ordinary Hodge periods on all smooth proper fibers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveFamilies
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
open DeligneFamilyMap (Family)
open DeligneMarkedModel (restrict fiber marking)
open DeligneCurveDimension (Small curves)
open DeligneGeometry (Mixed)
open DeligneClosedSupports (Algebraic)
open DeligneRealizations (original)
variable (A:Family K)

open DeligneCurveBase (Curves mixed structureOn)
open DeligneSubquotient (Has Both)
open DeligneIntrinsicFamilies (Proper)
variable [Curves A] [IsSeparated A.p.left] (k:ℕ)
variable [SmoothOfRelativeDimension 1 A.p.left] (b:Proper A) [DeligneMarkedModel.Eligible A]
omit [Algebra.FiniteType ℂ K] in
include b in
theorem agrees : mixed A k=DeligneMarkedModel.mixed A k := by
  funext x
  obtain ⟨p,i⟩:=b x
  have : SmoothOfRelativeDimension 1 (A.top x).hom :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.snd A.p.left (specMap x).left))
  have h:=DeligneDimensionOne.smooth (A.top x)
  exact (DeligneCurves.integral (curves (Curves.small (A:=A) x))
    (DeligneClosedSupports.immersion (fiberMap A.p (specMap x) A.i)) h k).trans
      (DeligneProperCurves.smooth h (DeligneMarkedModel.Eligible.finite (A:=A) x) k)

end SharpPeriods.DeligneCurveFamilies


end

/-! ## Smooth proper ambient curves after arbitrary base change -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveFamilies
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
open DeligneFamilyMap (Family)
open DeligneMarkedModel (restrict fiber marking)
open DeligneCurveDimension (Small curves)
open DeligneGeometry (Mixed)
open DeligneClosedSupports (Algebraic)
open DeligneRealizations (original)
variable (A:Family K)

open DeligneCurveBase (Curves mixed structureOn)
open DeligneSubquotient (Has Both)
open DeligneIntrinsicFamilies (Proper)
variable {J:Type} [CommRing J] [Algebra ℂ J] [Algebra.FiniteType ℂ J]
  (g:affine J⟶affine K) (b:Proper A)
include b in
theorem proper : Proper (restrict A g) := by
  intro y
  let e := fiber A g (specMap y)
  obtain ⟨p,i⟩ := b (original g (specMap y))
  have : IsIso e.hom.left := inferInstance
  have : IsIso e.inv.left := inferInstance
  refine ⟨?_,AlgebraicGeometry.IsIntegral.of_isIso e.inv.left⟩
  rw [show ((restrict A g).top y).hom=e.hom.left≫(A.top (original g (specMap y))).hom from e.hom.w.symm]
  infer_instance

variable [Curves A] [IsSeparated A.p.left] (D:DeligneMarkedReduction.Data g A)
abbrev model := DeligneMarkedArrows.model D
instance modelSep : IsSeparated (model A g D).p.left :=
  inferInstanceAs (IsSeparated (restrict A g).p.left)
instance modelSmall : Curves (model A g D) := ⟨Curves.small (A:=restrict A g)⟩
instance modelSmooth [SmoothOfRelativeDimension 1 A.p.left] : SmoothOfRelativeDimension 1 (model A g D).p.left :=
  inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.snd A.p.left g.left))
omit [Curves A] [IsSeparated A.p.left] in
include b in
theorem good : Proper (model A g D) := proper A g b
omit [Curves A] [IsSeparated A.p.left] in
include b in
theorem eligible [SmoothOfRelativeDimension 1 A.p.left] : DeligneMarkedModel.Eligible (model A g D) := by
  let B := model A g D
  have : IsFinite (B.i≫B.p).left := D.finite
  exact ⟨DeligneProjectiveCurves.family B.p (DeligneIntrinsicFamilies.projective B (good A g b D)),
    DeligneProjectiveVariation.finite B.p B.i⟩

end SharpPeriods.DeligneCurveFamilies


end

/-! ## Variation transfers through a model without hypotheses on the other fibers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveFamilies
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
open DeligneFamilyMap (Family)
open DeligneMarkedModel (restrict fiber marking)
open DeligneCurveDimension (Small curves)
open DeligneGeometry (Mixed)
open DeligneClosedSupports (Algebraic)
open DeligneRealizations (original)
variable (A:Family K)

open DeligneCurveBase (Curves mixed structureOn)
open DeligneSubquotient (Has Both)
open DeligneIntrinsicFamilies (Proper)
open DeligneMarkedReduction (Data)
variable {J L:Type} [CommRing J] [Algebra ℂ J] [Algebra.FiniteType ℂ J]
    [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    {A} [Curves A] [IsSeparated A.p.left] {g:affine J⟶affine K} (D:Data g A)
    (t:affine L⟶affine J) (u:A.supports (range (t≫g).left)) (v:(model A g D).supports (range t.left)) (k:ℕ)
theorem compare {d l:ℕ} :
    (Has (structureOn (model A g D) t v k) d l → Has (structureOn A (t≫g) u k) d l) ∧
    (Both (structureOn (model A g D) t v k) d l → Both (structureOn A (t≫g) u k) d l) := by
  let s:=DeligneMarkedArrows.comparison D t
  have h : DeligneSubflags.Sub (DeligneMarkedArrows.map u v k s.map)
      (structureOn A (t≫g) u k) (structureOn (model A g D) t v k) :=
    ⟨fun x => (s.bijective x k).1,DeligneCurveBase.respects u v k s.map⟩
  exact ⟨DeligneSubquotient.sub h le_rfl,DeligneSubquotient.subBoth h le_rfl⟩

variable [SmoothOfRelativeDimension 1 A.p.left] (b:Proper A)
    [DeligneMarkedModel.Eligible (model A g D)]
abbrev fibers : DeligneProjectiveVariation.Fibers (model A g D).p :=
  fun x => DeligneProjectiveCurves.profile (DeligneMarkedModel.Eligible.standard (A:=model A g D) x)
instance pure : DeligneFamilies.PureAt (model A g D).p (model A g D).i :=
  DeligneProjectiveVariation.pure (pr₂ A.p g) D.j (fibers D)
abbrev new := DeligneProjectiveVariation.M (model A g D).p (model A g D).i k t v
include b in
theorem transfer {d l:ℕ} :
    (Has (new D t v k) d l → Has (structureOn A (t≫g) u k) d l) ∧
    (Both (new D t v k) d l → Both (structureOn A (t≫g) u k) d l) := by
  have a := compare D t u v k (d:=d) (l:=l)
  have e : structureOn (model A g D) t v k=new D t v k := by
    unfold structureOn
    rw [agrees _ _ (good A g b D),DeligneMarkedModel.agrees,Family.agrees]
  rw [e] at a
  exact a

def Claims := ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
 {J L:Type} [CommRing J] [Algebra ℂ J] [Algebra.FiniteType ℂ J]
    [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    {A:Family K} [Curves A] [IsSeparated A.p.left] {g:affine J⟶affine K} (D:Data g A)
    (t:affine L⟶affine J) (u:A.supports (range (t≫g).left)) (v:(model A g D).supports (range t.left)) (k d l:ℕ),
    (Has (structureOn (model A g D) t v k) d l → Has (structureOn A (t≫g) u k) d l) ∧
    (Both (structureOn (model A g D) t v k) d l → Both (structureOn A (t≫g) u k) d l)
theorem verified : Claims := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D t u v k d l
  exact compare D t u v k

end SharpPeriods.DeligneCurveFamilies
