module

public import PeriodDeligneOpenCurveSystems
public import PeriodPureExcised

@[expose] public section

/-! # Higher relative cohomology comes from the compactification of each source -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveSources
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


open DeligneIntegralMarks (Integral)
open DeligneMultipleMarks (Reduced)
open DeligneOpenCurveSystems (reduced)
variable (T:Open A B) [SmoothOfRelativeDimension 1 B.p.left] (p:Proper B) (u:∀z,(T.removed z).Finite)
omit [Algebra.FiniteType ℂ K] in
include p u in
theorem higher (x:Character K) (k:ℕ) : Function.Surjective (field (k+2) T.map.arrow x) := by
  rcases T.statuses p x u with s | ⟨s,t⟩
  · have v:=PurePunctured.Compactification.whole s (k+2)
    exact fun y=>⟨0,@Subsingleton.elim _ v _ _⟩
  let D:=T.compactification p x (u x)
  rw [field,Map.computes]
  exact PureExcised.higher D s (T.map.mapped _) t k

structure Source (A:Family K) where
  X : Space
  E : Compactification X
  chart : Product A.p X

namespace Source
variable (s:Source A)
local instance : IsProper s.E.X.hom := PureIntrinsic.proper s.E.X
abbrev completion := DeligneProductGeometry.into s.chart (DeligneConstantCurves.product K s.E.X) s.E.i
abbrev full := s.completion.model
theorem finite (x:Character K) : (s.completion.removed x).Finite := by
  rw [completion,DeligneProductGeometry.removed,s.E.image,PureMarks.W,compl_compl]
  let e:=(DeligneConstantCurves.product K s.E.X).fiberIso (specMap x)
  have : IsIso e.hom.left := inferInstance
  exact s.E.Z.finite_toSet.preimage (along_inj e.hom).injOn

instance sep : IsSeparated s.full.p.left :=
  inferInstanceAs (IsSeparated (DeligneConstantCurves.family K s.E.X).p.left)
instance smooth : SmoothOfRelativeDimension 1 s.full.p.left :=
  inferInstanceAs (SmoothOfRelativeDimension 1 (DeligneConstantCurves.family K s.E.X).p.left)
theorem proper : Proper s.full := DeligneConstantCurves.proper K s.E.X
instance curves : Curves s.full:= DeligneCurveBase.smooth _ (fun x=>(s.proper x).2)

include s
omit [Algebra.FiniteType ℂ K]
theorem separated : IsSeparated A.p.left := by
  have := DeligneCurveModels.separated s.E
  exact DeligneProductSheets.separated s.chart
theorem regular : SmoothOfRelativeDimension 1 A.p.left := by
  have:=s.E.regular
  exact MorphismProperty.of_isPullback (P:=@SmoothOfRelativeDimension 1)
    (DeligneProductGeometry.structureSquare s.chart).flip inferInstance
theorem integral : Integral A := by
  intro x
  have:=s.E.domain
  let e:=s.chart.fiberIso (specMap x)
  have : IsIso e.inv.left:=inferInstance
  exact AlgebraicGeometry.IsIntegral.of_isIso e.inv.left
theorem small : Curves A := by
  have:=s.separated
  have:=s.regular
  exact DeligneCurveBase.smooth A s.integral
end Source
end SharpPeriods.DeligneCurveSources


end

/-! ## A uniform degree range for the intrinsic Hodge and weight systems -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveSources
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


open DeligneIntegralMarks (Integral)
open DeligneMultipleMarks (Reduced)
open DeligneOpenCurveSystems (reduced)
def start (k:ℕ):=if k=1 then 0 else k
def length (k:ℕ):=if k=1 then 3 else 1
variable (A) [Curves A] [IsSeparated A.p.left]
    {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    (g:affine L⟶affine K) (h:A.supports (range g.left))
abbrev All:=∀k,Admissible (structureOn A g h k) (start k) (length k)
theorem all (q:Admissible (structureOn A g h 1) 0 3) (w:Admissible (structureOn A g h 2) 2 1) :
    All A g h := by
  intro k
  rcases k with _ | _ | _ | k
  · exact (DeligneCurveVariationRange.zero A g h).2
  · exact q
  · exact w
  exact (DeligneCurveVariationRange.above A g h k _ _).2

variable {A} (s:Source A)
theorem Source.second (u:s.full.supports (range g.left)) (m:Both (structureOn s.full g u 2) 2 1) :
    Admissible (structureOn A g h 2) 2 1 := by
  have : IsProper s.E.X.hom:=PureIntrinsic.proper s.E.X
  have j (x):=higher s.completion (DeligneConstantCurves.proper K s.E.X) s.finite x 0
  exact (DeligneFamilyMap.quotient g h u 2 s.completion.map.arrow
    (DeligneCurveBase.maps (A:=s.full) s.completion.map _) j (a:=true) m).2

def Claims:=∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {A B:Family K} (T:Open A B) [SmoothOfRelativeDimension 1 B.p.left],
    Proper B → (∀z,(T.removed z).Finite) → ∀x k,Function.Surjective (field (k+2) T.map.arrow x)
theorem verified : Claims := by
  intro _ _ _ _ _ _ T _ p u
  exact higher T p u
end SharpPeriods.DeligneCurveSources
