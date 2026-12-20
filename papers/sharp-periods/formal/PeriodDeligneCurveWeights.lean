module

public import PeriodDeligneCurveFlags

@[expose] public section

/-! # Restriction to the absolute cohomology of the active normalizations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveWeights
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti
open scoped Schemes AlgebraicGeometry
open TopologicalSpace (Closeds)
open Scheme (IdealSheafData)
open DeligneMarked (Mark)
open DeligneExceptional (pair pre)
variable {X Y:Space} {M N:Mark X}

open DeligneClosedSupports

open DeligneIrreducibleComponents (Index piece enter)
open DeligneDimensionOne (degree Curve)

open DeligneCurveDimension (Types Curves subset exceptional)
open DeligneExceptional (projection)
variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]

open PurePunctured (Compactification)
open DeligneCurveModels (Model)
open DeligneCurveDimension (Small curves)
open DeligneMarked (arrow)
open DeligneExceptional (enlarge)

open DeligneCurveSheets (Sheets)
open DeligneCurves (mixed)
variable (t:Curves X) (m:Algebraic M) (R:Sheets M)

open DeligneSmoothComparison (target source op push bag split product onto forgets identifies)

open DeligneCurveFlags (weight weights hodge forms)
open DeligneExceptional (pull_comp)
open DeligneRelativeCup (strip)
abbrev bare (k:ℕ) (i:R.I) := pull k (arrow (R.f i) (mapsTo_empty _ M))
abbrev all (k:ℕ) := LinearMap.pi (bare R k)

omit [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom] in
theorem factor (k:ℕ) (i:R.I) :
    (bare R k i).comp (push R k)=(strip (bag R i) k).comp (op R k i) := by
  unfold bare push strip op DelignePairWeights.pull
  rw [←pull_comp,←pull_comp];congr 1

omit [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom] in
theorem compute (k:ℕ) (i:R.I) (x:Cohomology (pair R.B) k) :
    bare R k i (push R k x)=strip (bag R i) k (op R k i x) :=
  LinearMap.congr_fun (factor R k i) x

omit [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom] in
theorem full (k:ℕ) : Surjective (all R (k+1)) := by
  intro z
  choose y w using fun i => DeligneExceptional.onto (R.total i) (empty_subset (bag R i)) (Nat.succ_pos k) (z i)
  obtain ⟨a,ha⟩ := (split R (k+1)).surjective y
  refine ⟨push R _ a,funext fun i => ?_⟩
  change bare R _ i (push R _ a)=z i
  rw [compute,←DeligneSmoothComparison.projs]
  change strip (bag R i) _ (split R (k+1) a i)=_
  rw [ha];exact w i

omit [CompactSpace X.left] in
include m in
theorem inject (k:ℕ) : Injective (all R (k+2)) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  obtain ⟨y,rfl⟩ := onto m R (k+1) x
  have h : y=0 := DeligneCurveFlags.faithful R _ y fun i => by
    have := DeligneModification.hausdorff (R.U i)
    have := (R.total i).to_subtype
    have s := Local.bijective_pull _ _ (DeligneFiniteMarks.iso (empty_subset (bag R i)) k)
    apply s.1
    change strip (bag R i) _ (op R _ i y)=_
    rw [map_zero,←compute]
    exact congrFun hx i
  rw [h,map_zero]

end SharpPeriods.DeligneCurveWeights


end

/-! ## The weight steps in terms of compactification and ordinary restriction -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveWeights
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti
open scoped Schemes AlgebraicGeometry
open TopologicalSpace (Closeds)
open Scheme (IdealSheafData)
open DeligneMarked (Mark)
open DeligneExceptional (pair pre)
variable {X Y:Space} {M N:Mark X}

open DeligneClosedSupports

open DeligneIrreducibleComponents (Index piece enter)
open DeligneDimensionOne (degree Curve)

open DeligneCurveDimension (Types Curves subset exceptional)
open DeligneExceptional (projection)
variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]

open PurePunctured (Compactification)
open DeligneCurveModels (Model)
open DeligneCurveDimension (Small curves)
open DeligneMarked (arrow)
open DeligneExceptional (enlarge)

open DeligneCurveSheets (Sheets)
open DeligneCurves (mixed)
variable (t:Curves X) (m:Algebraic M) (R:Sheets M)

open DeligneSmoothComparison (target source op push bag split product onto forgets identifies)

open DeligneCurveFlags (weight weights hodge forms)
open DeligneExceptional (pull_comp)
open DeligneRelativeCup (strip)
abbrev compact (i:R.I) : Submodule ℂ (Cohomology (pair (∅:Mark (R.U i))) 1) :=
  (PureMarks.res (X:=PureCharts.SpaceOf (R.D i).X) (R.D i).Z).range.comap
    (PureRelative.equiv (X:=PureCharts.SpaceOf (R.D i).X) (Y:=PureCharts.SpaceOf (R.U i)) (M:=(R.D i).Z) (R.D i).points).symm.toLinearMap

theorem zero (y:Cohomology (pair R.B) 1) :
    y∈(target t m R 1).W 0 ↔ all R 1 (push R 1 y)=0 := by
  rw [weight]
  have a (i:R.I) : op R 1 i y∈(source R 1 i).W 0 ↔ bare R 1 i (push R 1 y)=0 := by
    change op R 1 i y∈((R.D i).degreeOne (R.total i)).W 0 ↔ _
    rw [Compactification.W,ite_eq_right (by decide),ite_eq_left rfl,compute]
    rfl
  exact ⟨fun h => funext fun i => (a i).mp (h i),fun h i => (a i).mpr (congrFun h i)⟩

theorem one (y:Cohomology (pair R.B) 1) :
    y∈(target t m R 1).W 1 ↔ ∀i,bare R 1 i (push R 1 y)∈compact R i := by
  rw [weight]
  refine forall_congr' fun i => ?_
  change op R 1 i y∈((R.D i).degreeOne (R.total i)).W 1 ↔ _
  rw [Compactification.W,ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_left rfl,compute]
  rfl

theorem W₀ : (mixed t m 1).W 0=(all R 1).ker := by
  rw [←((forgets t m R 1).identifies (onto m R 0) 0).2]
  have h : (target t m R 1).W 0=(all R 1).ker.comap (push R 1) := Submodule.ext (zero t m R)
  rw [h,Submodule.map_comap_eq_of_surjective (onto m R 0)]

theorem W₁ (x:Cohomology (pair M) 1) :
    x∈(mixed t m 1).W 1 ↔ ∀i,bare R 1 i x∈compact R i := by
  rw [←((forgets t m R 1).identifies (onto m R 0) 1).2]
  constructor
  · rintro ⟨y,h,rfl⟩;exact (one t m R y).mp h
  intro h
  obtain ⟨y,rfl⟩ := onto m R 0 x
  exact ⟨y,(one t m R y).mpr h,rfl⟩

structure Claims : Prop where
  formula : ∀(X:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    (s:Small X) (M:Mark X) (m:Algebraic M) (R:Sheets M),
    (mixed (curves s) m 1).W 0=(all R 1).ker ∧
      (∀x,x∈(mixed (curves s) m 1).W 1 ↔ ∀i,bare R 1 i x∈compact R i) ∧
      Surjective (all R 1) ∧ ∀k,Bijective (all R (k+2))
theorem verified : Claims := ⟨fun _ _ _ _ s _ m R =>
  ⟨W₀ (curves s) m R,W₁ (curves s) m R,full R 0,fun k => ⟨inject m R k,full R (k+1)⟩⟩⟩
end SharpPeriods.DeligneCurveWeights
