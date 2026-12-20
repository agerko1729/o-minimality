module

public import PeriodDeligneOnePuncture
public import PeriodDeligneCurveResidues

@[expose] public section

/-! # Admissibility for fixed open curves with one puncture on each sheet -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOpenCurveStrata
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

open DeligneProjectiveSources (Source)

open DeligneProductSheets (standard model source sheet ready)
open DeligneConstantCurves (Concludes)
variable (d:Product A.p X) (D:Compactification X)
local instance : IsProper D.X.hom:=PureIntrinsic.proper D.X
abbrev completion := DeligneProductGeometry.into d (DeligneConstantCurves.product K D.X) D.i
theorem narrow (s:D.Z.card≤1) : (completion d D).narrow := by
  intro x
  rw [completion,DeligneProductGeometry.removed,D.image,PureMarks.W,compl_compl]
  let e:=(DeligneConstantCurves.product K D.X).fiberIso (specMap x)
  have : IsIso e.hom.left:=inferInstance
  exact fun _ hy _ hz => along_inj e.hom (Finset.card_le_one.mp s _ hy _ hz)
def guide (s:D.Z.card≤1) : Source A :=
    DeligneOnePuncture.source (completion d D) (DeligneConstantCurves.proper K D.X) (narrow d D s)
theorem local' (s:D.Z.card≤1) : Local (guide d D s).B.p:=DeligneConstantCurves.trivializes K D.X

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    (s:Small X) (R:DeligneCurveSheets.Sheets (∅:Mark X)) [∀i,IsFinite (R.f i).left]
omit [CompactSpace X.left] in
include d s in
theorem covers (h:∀i:R.I,(R.D i).Z.card≤1) : Concludes A := by
  have:=DeligneProductSheets.separated d
  have:=DeligneConstantCurves.curves d s
  let u (i:R.I):Source (source d R i):=guide (sheet d R i) (R.D i) (h i)
  refine ⟨inferInstance,inferInstance,DeligneUnmarkedDescent.reduce ?_
     (DeligneProjectiveSources.descent (model d R) u (ready d R))⟩
  exact fun _ i=>local' (sheet d R i) (R.D i) (h i)

abbrev Low:=DeligneCurveResidues.Narrow (curves s) (DeligneClosedSupports.finite (X:=X) finite_empty)
include d in
theorem unconditional (h:Low s) : Concludes A :=
  covers d s (standard s) ((DeligneCurveResidues.criterion _ _ (standard s)).mp h)

def Claims:=∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] {A:Family K} {X:Space}
    (_:Product A.p X) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom] (s:Small X),
    Low s → Concludes A
theorem verified : Claims:=@unconditional

end SharpPeriods.DeligneOpenCurveStrata
