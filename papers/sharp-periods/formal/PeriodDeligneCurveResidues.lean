module

public import PeriodDeligneCurvePeriods

@[expose] public section

/-! # The top weight of relative cohomology of a curve -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveResidues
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

open DeligneCurveWeights (bare full compact)
open PureCharts (SpaceOf)
attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve PureOpen.finite_ambient
abbrev family (i:R.I) := PureTate.Plane ↥(R.D i).Z
abbrev individual (i:R.I) : Cohomology (pair (∅:Mark (R.U i))) 1 →ₗ[ℂ] family R i :=
    (PureOpen.period (R.D i).circles).comp ((R.D i).transfer 1).symm.toLinearMap
abbrev periods := LinearMap.pi fun i => (individual R i).comp (bare R 1 i)
omit [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom] in
theorem surjective : Surjective (periods R) := by
  intro w
  have b (i:R.I) : Surjective (individual R i) :=
    (R.D i).open_curve.surjective.comp ((R.D i).transfer 1).symm.surjective
  choose u h using fun i => b i (w i)
  obtain ⟨a,ha⟩:=full R 0 u
  refine ⟨a,funext fun i => ?_⟩
  exact (congrArg (individual R i) (congrFun ha i)).trans (h i)

theorem kernel : (periods R).ker=(mixed t m 1).W 1 := by
  ext x
  rw [LinearMap.mem_ker,DeligneCurveWeights.W₁ t m R]
  have a (i:R.I) : periods R x i=0 ↔ bare R 1 i x∈compact R i := by
    unfold DeligneCurveWeights.compact
    rw [←(R.D i).open_curve.kernel]
    rfl
  exact ⟨fun h i => (a i).mp (congrFun h i),fun h => funext fun i => (a i).mpr (h i)⟩
abbrev codimension : ℕ := letI:=Fintype.ofFinite R.I;∑i:R.I,((R.D i).Z.card-1)
theorem rank : Module.finrank ℂ ((mixed t m 1).W 1)+codimension R=Module.finrank ℂ (Cohomology (pair M) 1) := by
  let :=Fintype.ofFinite R.I
  have :=RationalHodge.finite (m.full 1)
  have p := (periods R).finrank_range_add_finrank_ker
  rw [kernel t m R,LinearMap.range_eq_top.mpr (surjective R),finrank_top,Module.finrank_pi_fintype] at p
  change (∑i:R.I,Module.finrank ℂ (family R i)) + _ = _ at p
  simp only [family,PureTate.dimension,Fintype.card_coe] at p
  exact (Nat.add_comm _ _).trans p

end SharpPeriods.DeligneCurveResidues


end

/-! ## Curves with no top-weight contribution -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveResidues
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

open DeligneCurveWeights (bare full compact)
open PureCharts (SpaceOf)
attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve PureOpen.finite_ambient
def Narrow:=(mixed t m 1).W 1=⊤
theorem criterion : Narrow t m ↔ ∀i:R.I,(R.D i).Z.card≤1 := by
  let :=Fintype.ofFinite R.I
  have :=RationalHodge.finite (m.full 1)
  have a:=rank t m R
  constructor
  · intro h i
    rw [show (mixed t m 1).W 1=⊤ from h,finrank_top] at a
    have b : ((R.D i).Z.card-1)≤codimension R := Finset.single_le_sum (f:=fun j => (R.D j).Z.card-1)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have c:codimension R=0:=Nat.add_left_cancel (a.trans (Nat.add_zero _).symm)
    omega
  intro h
  have b : codimension R=0:= Finset.sum_eq_zero (fun j _ => Nat.sub_eq_zero_of_le (h j))
  rw [b,Nat.add_zero] at a
  exact Submodule.eq_top_of_finrank_eq a

def Claims:=∀(X:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    (s:Small X) (M:Mark X) (m:Algebraic M) (R:Sheets M),
    Surjective (periods R) ∧ (periods R).ker=(mixed (curves s) m 1).W 1 ∧
    Module.finrank ℂ ((mixed (curves s) m 1).W 1)+codimension R=Module.finrank ℂ (Cohomology (pair M) 1) ∧
    (Narrow (curves s) m ↔ ∀i:R.I,(R.D i).Z.card≤1)
theorem verified : Claims:=fun _ _ _ _ s _ m R =>
  ⟨surjective R,kernel (curves s) m R,rank (curves s) m R,criterion (curves s) m R⟩

end SharpPeriods.DeligneCurveResidues
