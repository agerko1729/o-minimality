module

public import PeriodDeligneUnmarkedDescent

@[expose] public section

/-! # The smooth proper product families -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneConstantCurves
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

open DeligneArrows (marks)
open DeligneMarkDichotomy (Full)
open DeligneSystems (Admissible)
open IsotrivialCurves (Local)

open DeligneArrows (Map replace)
open DeligneFamilyMap (field)
open DeligneExcision (UniqueAway)
open DeligneUnpointedCover (Ready joint)
variable {ι:Type}

open DeligneCurveFamilyDescent (Piecewise Stratified)
open DeligneMultipleModel (Presentation)
open DeligneClosedSupports (complex)
open DeligneMarked (Mark)
open DeligneExceptional (pre)

open IntrinsicFibers (Product)
open ProjectiveMotion (ambient base target)
open DeligneUnmarkedDescent (Cover)
variable {X:Space} {A}
variable (K) (X:Space) [IsProper X.hom]
abbrev space := ambient (affine K) X
abbrev projection := base (affine K) X
instance : IsProper (projection K X).left :=
  inferInstanceAs (IsProper (Limits.pullback.fst (affine K).hom X.hom))
instance : LocallyOfFiniteType (space K X).hom := by
  rw [←(projection K X).w];infer_instance
instance : CompactSpace (space K X).left :=
  ⟨QuasiCompact.isCompact_preimage (f:=(projection K X).left) univ isOpen_univ isCompact_univ⟩
def family : Family K where
  X:=space K X
  Y:=space K X
  p:=projection K X
  i:=𝟙 _
def product : Product (family K X).p X:=⟨Iso.refl _,Category.id_comp _⟩
instance : IsSeparated (family K X).p.left:=inferInstanceAs (IsSeparated (projection K X).left)
variable [SmoothOfRelativeDimension 1 X.hom] [AlgebraicGeometry.IsIntegral X.left]
instance : SmoothOfRelativeDimension 1 (family K X).p.left:=
  inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.fst (affine K).hom X.hom))
theorem trivializes : Local (family K X).p := IsotrivialCurves.Fixed.local
  ⟨X,DeligneSmoothCompletion.projective,inferInstance,inferInstance,⟨product K X⟩⟩
theorem proper : Proper (family K X) := by
  let q:=IsotrivialCurves.Local.curves (trivializes K X)
  intro x
  have:=(q x).1
  exact ⟨PureIntrinsic.proper ((family K X).top x),(q x).2⟩

end SharpPeriods.DeligneConstantCurves


end

/-! ## The normalization presentation on a product -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneConstantCurves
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

open DeligneArrows (marks)
open DeligneMarkDichotomy (Full)
open DeligneSystems (Admissible)
open IsotrivialCurves (Local)

open DeligneArrows (Map replace)
open DeligneFamilyMap (field)
open DeligneExcision (UniqueAway)
open DeligneUnpointedCover (Ready joint)
variable {ι:Type}

open DeligneCurveFamilyDescent (Piecewise Stratified)
open DeligneMultipleModel (Presentation)
open DeligneClosedSupports (complex)
open DeligneMarked (Mark)
open DeligneExceptional (pre)

open IntrinsicFibers (Product)
open ProjectiveMotion (ambient base target)
open DeligneUnmarkedDescent (Cover)
variable {X:Space} {A}
variable (d:Product A.p X) (R:DeligneCurveSheets.Sheets (∅:Mark X))
  [∀i,IsProper (R.U i).hom]
abbrev sources (i:R.I):=family K (R.U i)
abbrev chart (i:R.I):=product K (R.U i)
abbrev map (i:R.I):=d.lift (sources (K:=K) R i).p ((chart (K:=K) R i).coord≫R.f i)
abbrev bad := pre d.coord R.B
omit [Algebra.FiniteType ℂ K] [∀i,IsProper (R.U i).hom] in
theorem exception (x:Character K) : (pre (inclusion A.p (specMap x)) (bad d R)).Finite := by
  have a:R.B.Finite:=by simpa using R.extra
  let e:=d.fiberIso (specMap x)
  have : IsIso e.hom.left:=inferInstance
  apply (a.preimage (along_inj e.hom).injOn).subset
  intro y hy
  change along (inclusion A.p (specMap x)≫d.coord) y∈R.B
  rw [along_comp]
  exact hy

theorem lift (u:Point A.X) (h:u∉bad d R) : ∃!z,joint (map d R) z=u := by
  obtain ⟨⟨i,v⟩,e,t⟩:=R.ready.outside (along d.coord u) h
  change v≫R.f i=u≫d.coord at e
  let z:Point (sources (K:=K) R i).X:=(chart R i).lift (u≫A.p) v
  have a : z≫map d R i=u := by
    apply d.ext
    · rw [Category.assoc,map,d.fst];exact (chart R i).fst ..
    rw [Category.assoc,map,d.snd,←Category.assoc]
    exact (congrArg (·≫R.f i) ((chart R i).snd _ _)).trans e
  refine ⟨⟨i,z⟩,a,?_⟩
  rintro ⟨j,w⟩ hw
  change w≫map d R j=u at hw
  have q:(w≫(chart R j).coord)≫R.f j=u≫d.coord := by
    rw [←hw,Category.assoc w (map d R j),Category.assoc w (chart R j).coord,map,d.snd]
  have y:=t ⟨j,w≫(chart R j).coord⟩ q
  have s:j=i:=congrArg Sigma.fst y
  subst j
  apply congrArg (Sigma.mk i)
  apply (chart R i).ext
  · exact (congrArg (w≫·) (d.fst _ _).symm).trans
      ((Category.assoc w (map d R i) A.p).symm.trans
      ((congrArg (·≫A.p) hw).trans ((chart R i).fst _ _).symm))
  exact (eq_of_heq (Sigma.mk.inj y).2).trans ((chart R i).snd _ _).symm

def cover [LocallyOfFiniteType X.hom] : Cover A (sources R) where
  f:=map d R
  square i:=d.fst _ _
  exception:=bad d R
  closed:=(DeligneClosedSupports.finite (by simpa using R.extra)).pull d.coord
  finite x:=(exception d R x).subset sdiff_subset
  outside u h:=lift d R u (fun t => h (.inr t))

end SharpPeriods.DeligneConstantCurves


end

/-! ## All markings on arbitrary fixed proper curves -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneConstantCurves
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

open DeligneArrows (marks)
open DeligneMarkDichotomy (Full)
open DeligneSystems (Admissible)
open IsotrivialCurves (Local)

open DeligneArrows (Map replace)
open DeligneFamilyMap (field)
open DeligneExcision (UniqueAway)
open DeligneUnpointedCover (Ready joint)
variable {ι:Type}

open DeligneCurveFamilyDescent (Piecewise Stratified)
open DeligneMultipleModel (Presentation)
open DeligneClosedSupports (complex)
open DeligneMarked (Mark)
open DeligneExceptional (pre)

open IntrinsicFibers (Product)
open ProjectiveMotion (ambient base target)
open DeligneUnmarkedDescent (Cover)
variable {X:Space} {A}
variable (d:Product A.p X) (s:Small X)
omit [Algebra.FiniteType ℂ K] in
include d s in
theorem curves : Curves A := ⟨fun x => DeligneDimensionBound.isomorphic s (d.fiberIso (specMap x))⟩
variable [IsProper X.hom]
omit [Algebra.FiniteType ℂ K] in
include d in
theorem separated : IsSeparated A.p.left := by
  rw [←d.first,Over.comp_left]
  have : IsIso d.iso.hom.left:=inferInstance
  have : IsProper (base (affine K) X).left:=inferInstanceAs (IsProper (projection K X).left)
  infer_instance

theorem properSource [CompactSpace X.left] (i:DeligneCurveSheets.Active (∅:Mark X)) :
    IsProper (DeligneCurveSheets.normal i).Y.hom := by
  let a:=DeligneCurveSheets.link i
  have : IsFinite a.left:=inferInstanceAs (IsFinite ((DeligneCurveSheets.normal i).f.left≫
    (DeligneIrreducibleComponents.enter i.val).left))
  rw [←a.w];infer_instance

abbrev Concludes (A:Family K):= ∃(_:Curves A) (_:IsSeparated A.p.left),Stratified A True
include d s in
theorem unconditional : Concludes A := by
  have := curves d s
  have := separated d
  have : CompactSpace X.left := ⟨QuasiCompact.isCompact_preimage (f:=X.hom) univ isOpen_univ isCompact_univ⟩
  let R:=DeligneCurveSheets.sheets (DeligneCurveDimension.curves s) (DeligneClosedSupports.finite (X:=X) finite_empty)
  have q (i:R.I) : IsProper (R.U i).hom:=properSource i
  refine ⟨inferInstance,inferInstance,DeligneUnmarkedDescent.reduce ?_
    (DeligneUnmarkedDescent.stratified (cover d R) (fun i => proper K (R.U i)))⟩
  exact fun _ i => trivializes K (R.U i)

def Claims := ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {A:Family K} {X:Space},Product A.p X → Small X → [IsProper X.hom] → Concludes A
theorem verified : Claims:=@unconditional

end SharpPeriods.DeligneConstantCurves
