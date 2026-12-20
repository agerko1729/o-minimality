module

public import PeriodDeligneProductSheets
public import PeriodPureExcised

@[expose] public section

/-! # Relative pullback on arbitrary markings and at most one puncture -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOnePuncture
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
variable (T:Open A B) [IsSeparated B.p.left] [SmoothOfRelativeDimension 1 B.p.left]
    (p:Proper B) (u:T.narrow)
omit [Algebra.FiniteType ℂ K] [IsSeparated B.p.left] in
include p u in
theorem onto (x:Character K) (k:ℕ) : Surjective (field (k+1) T.map.arrow x) := by
  rcases T.statuses p x (fun z => (u z).finite) with s | ⟨s,t⟩
  · have v:=PurePunctured.Compactification.whole s (k+1)
    exact fun y=>⟨0,@Subsingleton.elim _ v _ _⟩
  let D:=T.compactification p x (u x).finite
  have m : D.Z.card≤1:=Finset.card_le_one.mpr (by
    intro a ha b hb
    exact u x ((u x).finite.mem_toFinset.mp ha) ((u x).finite.mem_toFinset.mp hb))
  rw [field,Map.computes]
  exact PureExcised.surjective D s m t (T.map.mapped _) k
def source : Source A where
  B:=T.model
  sep:=inferInstanceAs (IsSeparated B.p.left)
  smooth:=inferInstanceAs (SmoothOfRelativeDimension 1 B.p.left)
  good:=p
  u:=T.map
  onto:=onto T p u

def Concludes (A B:Family K):=∃(_:Curves A) (_:IsSeparated A.p.left),Stratified A (Local B.p)
include T p u in
theorem stratified : Concludes A B := by
  have:=T.separated
  have:=T.small p (fun x => (u x).finite)
  exact ⟨inferInstance,inferInstance,(source T p u).stratified⟩

def Claims:=∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  {A B:Family K} (T:Open A B) [IsSeparated B.p.left] [SmoothOfRelativeDimension 1 B.p.left],
    Proper B → T.narrow → Concludes A B
theorem verified : Claims:=@stratified

end SharpPeriods.DeligneOnePuncture
