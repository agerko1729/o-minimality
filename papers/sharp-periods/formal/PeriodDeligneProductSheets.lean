module

public import PeriodDeligneProductGeometry

@[expose] public section

/-! # Products of open source curves -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProductSheets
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

variable {B:Family K}
open DeligneUnmarkedDescent (entering realizes)
open PurePunctured (Compactification)

open DeligneCurveVariationRange (Outcome)
open DeligneOpenFamilies (Open)

open DeligneProductGeometry (family product)
open DeligneCurveSheets (Sheets)
variable (d:Product A.p X) (R:DeligneCurveSheets.Sheets (∅:Mark X))
abbrev sources (i:R.I):=family K (R.U i)
abbrev chart (i:R.I):=product K (R.U i)
abbrev map (i:R.I):=d.lift (sources (K:=K) R i).p ((chart (K:=K) R i).coord≫R.f i)
abbrev bad := pre d.coord R.B
omit [Algebra.FiniteType ℂ K] in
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

end SharpPeriods.DeligneProductSheets


end

/-! ## The finite normalizing family has the required comparison -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProductSheets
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

variable {B:Family K}
open DeligneUnmarkedDescent (entering realizes)
open PurePunctured (Compactification)

open DeligneCurveVariationRange (Outcome)
open DeligneOpenFamilies (Open)

open DeligneProductGeometry (family product)
open DeligneCurveSheets (Sheets)
variable (d:Product A.p X)
omit [Algebra.FiniteType ℂ K] in
include d in
theorem separated [IsSeparated X.hom] : IsSeparated A.p.left :=
  MorphismProperty.of_isPullback (P:=@IsSeparated) (DeligneProductGeometry.structureSquare d).flip inferInstance
variable (R:Sheets (∅:Mark X)) [LocallyOfFiniteType X.hom]
abbrev model:=(cover d R).presentation
abbrev source:=(cover d R).source
abbrev sheet (i:R.I) : Product (source d R i).p (R.U i):=chart R i
instance (i:R.I) : IsSeparated (source d R i).p.left:=separated (sheet d R i)
instance (i:R.I) : Curves (source d R i):=DeligneConstantCurves.curves (sheet d R i)
  (DeligneDimensionBound.integral (.inl (DeligneDimensionOne.smooth (R.U i))))

variable [IsSeparated X.hom] [∀i,IsFinite (R.f i).left]
theorem ready (x:Character K) : Ready ((model d R).f x) ((model d R).J.mark x) where
  each i:=Nonempty.map (along ((sheet d R i).fiberIso (specMap x)).inv) (DeligneMultipleModel.nonempty _)
  closed i:=by
    have:=separated d
    have b : IsFinite ((model d R).u i).f.left:=
      inferInstanceAs (IsFinite (DeligneProductGeometry.map (chart (K:=K) R i) d (R.f i)).left)
    exact (RelativeBetti.BaseChange.Ultra.proper ((model d R).f x i)).isClosedMap
  outside:=(model d R).unique x

variable [CompactSpace X.left] (s:Small X)
abbrev standard:=DeligneCurveSheets.sheets (DeligneCurveDimension.curves s) (DeligneClosedSupports.finite (X:=X) finite_empty)
instance (i:(standard s).I) : IsFinite ((standard s).f i).left :=
  inferInstanceAs (IsFinite ((DeligneCurveSheets.normal i).f.left≫(DeligneIrreducibleComponents.enter i.val).left))

def Claims := ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] {A:Family K} {X:Space}
    [LocallyOfFiniteType X.hom] [IsSeparated X.hom] [CompactSpace X.left] (s:Small X) (d:Product A.p X)
    (x:Character K),Ready ((model d (standard s)).f x) ((model d (standard s)).J.mark x)
theorem verified : Claims:=fun s d x=>ready d (standard s) x

end SharpPeriods.DeligneProductSheets
