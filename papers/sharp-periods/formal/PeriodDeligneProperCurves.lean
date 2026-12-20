module

public import PeriodDeligneIntegralCurves
public import PeriodPureCompactPair

@[expose] public section

/-! # Ordinary and logarithmic de Rham give identical flags on a proper curve -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProperCurves
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti DeligneGeometry
open scoped Schemes
open DeligneMarked (Mark arrow)
open DeligneExceptional (Unique pair enlarge)
open PurePunctured (Compactification)
open PurePunctured.Compactification (Allowed)
open DeligneFiniteModification (Theory)
open DeligneDimensionOne (Curve)
variable {X Y:Space} {M:Mark X} {N:Mark Y}
open DeligneCurveModels (Model)
open DeligneCurveDegrees (trivialStructure)
open DeligneEffective (Effective)
open DeligneGradedPolarization (All)
open PurePunctured.Compactification (whole)


open DeligneTerms (Pure)
variable [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
    [IsProper X.hom] [Pure X]
theorem smooth (h:Curve X) (e:M.Finite) (k:ℕ) :
    DeligneIntegralCurves.mixed h (.inl e) k=DeligneMarked.mixed e k := by
  have := DeligneSmoothCompletion.projective (X:=X)
  let D := DeligneSmoothCurves.model X
  rw [(DeligneIntegralCurves.intrinsic h (.inl e) k).smooth D]
  unfold Compactification.relative;rw [dite_eq_left e]
  exact PureCompactPair.agrees e D k

end SharpPeriods.DeligneProperCurves


end

/-! ## A proper finite modification gives the intrinsic mixed structure -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProperCurves
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti DeligneGeometry
open scoped Schemes
open DeligneMarked (Mark arrow)
open DeligneExceptional (Unique pair enlarge)
open PurePunctured (Compactification)
open PurePunctured.Compactification (Allowed)
open DeligneFiniteModification (Theory)
open DeligneDimensionOne (Curve)
variable {X Y:Space} {M:Mark X} {N:Mark Y}
open DeligneCurveModels (Model)
open DeligneCurveDegrees (trivialStructure)
open DeligneEffective (Effective)
open DeligneGradedPolarization (All)
open PurePunctured.Compactification (whole)
variable [LocallyOfFiniteType X.hom] [IsSeparated X.hom]

open DeligneTerms (Pure)
variable [CompactSpace X.left] (T:DeligneExceptional.Model X)
    [AlgebraicGeometry.IsIntegral T.Y.left] [SmoothOfRelativeDimension 1 T.Y.hom]
    [IsProper T.Y.hom]

def model : Model X := ⟨T.Y,T.f,DeligneSmoothCurves.model T.Y,T.E,T.fin,T.outside⟩

variable (L:T.Large M)
def large : (model T).data.Large M := ⟨L.B,L.total,L.larger,L.enough⟩
theorem same (k:ℕ) : L.result k=(large T L).result k := by
  have := DeligneSmoothCompletion.projective (X:=T.Y)
  have v := (large T L).maps k
  change ((large T L).totalSpace k).Maps ((DeligneSmoothCurves.model T.Y).mixed (DeligneExceptional.preimage T.f L.total) k)
    (L.op k) at v
  rw [PureCompactPair.agrees] at v
  have r := DeligneTransport.common _ (L.bijective k).1 (L.maps k) v
  cases k with
  | zero => rfl
  | succ k =>
    have t := (large T L).projects (k+1)
    rw [←r] at t
    exact DeligneEffective.unique _ _ (DeligneExceptional.onto L.total L.larger (Nat.succ_pos k))
      (L.projects (k+1)) t

theorem agrees (R:Model X) (k:ℕ) : L.result k=DeligneIntegralCurves.value R (.inl L.fin) k := by
  exact (same T L k).trans ((DeligneCurveModels.independent (large T L) (R.data.union L.fin) k).trans
    (DeligneIntegralCurves.finite R _ L.fin k).symm)

theorem intrinsic [AlgebraicGeometry.IsIntegral X.left] (h:Curve X) (k:ℕ) :
    L.result k=DeligneIntegralCurves.mixed h (.inl L.fin) k :=
  agrees T L (DeligneIntegralCurves.model h) k

end SharpPeriods.DeligneProperCurves


end

/-! ## Comparison with proper presentations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProperCurves
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti DeligneGeometry
open scoped Schemes
open DeligneMarked (Mark arrow)
open DeligneExceptional (Unique pair enlarge)
open PurePunctured (Compactification)
open PurePunctured.Compactification (Allowed)
open DeligneFiniteModification (Theory)
open DeligneDimensionOne (Curve)
variable {X Y:Space} {M:Mark X} {N:Mark Y}
open DeligneCurveModels (Model)
open DeligneCurveDegrees (trivialStructure)
open DeligneEffective (Effective)
open DeligneGradedPolarization (All)
open PurePunctured.Compactification (whole)
variable [LocallyOfFiniteType X.hom] [IsSeparated X.hom]

open DeligneTerms (Pure)
structure Claims : Prop where
  smooth : ∀(X:Space) [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
    [IsProper X.hom] [Pure X] (M:Mark X) (h:Curve X) (e:M.Finite) (k:ℕ),
      DeligneIntegralCurves.mixed h (.inl e) k=DeligneMarked.mixed e k
  singular : ∀(X:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    (T:DeligneExceptional.Model X) [AlgebraicGeometry.IsIntegral T.Y.left]
    [SmoothOfRelativeDimension 1 T.Y.hom] [IsProper T.Y.hom] (M:Mark X) (L:T.Large M) (R:Model X) (k:ℕ),
      L.result k=DeligneIntegralCurves.value R (.inl L.fin) k
theorem verified : Claims := ⟨fun _ _ _ _ _ _ => smooth,fun _ _ _ _ T _ _ _ _ => agrees T⟩

end SharpPeriods.DeligneProperCurves
