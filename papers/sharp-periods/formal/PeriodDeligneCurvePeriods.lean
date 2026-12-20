module

public import PeriodDeligneCurveWeights

@[expose] public section

/-! # Unique logarithmic lifts of the Hodge filtration -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurvePeriods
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

open DeligneCurveWeights (bare)
abbrev Presentation := ∀i:R.I,PureThirdKind.Presentation (R.D i).X
def presentation : Presentation R := fun i => (PureThirdKind.scheme (R.D i).X).1.some
abbrev Classes := Cohomology (pair R.B) 1
abbrev Coefficients := ∀i:R.I,PureTangent.Values (R.D i).X
abbrev Values := Classes R × Coefficients R
abbrev periods (y:Classes R) : Coefficients R := fun i => (R.D i).residue (op R 1 i y)
def Represents (P:Presentation R) (x:Cohomology (pair M) 1) (v:Values R) :=
    push R 1 v.1=x ∧ ∀i,(R.D i).Represents (P i) (op R 1 i v.1) (v.2 i)

theorem expression (P:Presentation R) (x:Cohomology (pair M) 1) (v:Values R) :
    Represents R P x v ↔ push R 1 v.1=x ∧ v.1∈(target t m R 1).F 1 ∧ v.2=periods R v.1 := by
  rw [Represents,hodge]
  refine and_congr_right (fun _ => ?_)
  have p (i:R.I) := (R.D i).periods (R.total i) (P i) (op R 1 i v.1) (v.2 i)
  exact ⟨fun z => ⟨fun i => ((p i).mp (z i)).1,funext fun i => ((p i).mp (z i)).2⟩,
    fun z i => (p i).mpr ⟨z.1 i,congrFun z.2 i⟩⟩

theorem faithful : Set.InjOn (push R 1) ((target t m R 1).F 1) := by
  intro x hx y hy e
  apply sub_eq_zero.mp
  have z : x-y∈(target t m R 1).W 0 := by
    apply (DeligneCurveWeights.zero t m R _).mpr
    rw [map_sub,e,sub_self,map_zero]
  have d := (DeligneCurves.intrinsic t (R.closed m) 1).effective.neutral _ false (show (0:ℤ)<1 by omega)
  exact d.le ⟨((target t m R 1).F 1).sub_mem hx hy,z⟩

theorem logarithmic (P:Presentation R) (x:Cohomology (pair M) 1) :
    x∈(mixed t m 1).F 1 ↔ ∃!v,Represents R P x v := by
  rw [←((forgets t m R 1).identifies (onto m R 0) 1).1]
  constructor
  · rintro ⟨y,hy,e⟩
    refine ⟨(y,periods R y),(expression t m R P x _).mpr ⟨e,hy,rfl⟩,fun w hw => ?_⟩
    obtain ⟨h,s,d⟩ := (expression t m R P x w).mp hw
    have g : w.1=y := faithful t m R s hy (h.trans e.symm)
    exact Prod.ext g (d.trans (congrArg (periods R) g))
  rintro ⟨v,h,_⟩
  obtain ⟨z,a,_⟩ := (expression t m R P x v).mp h
  exact ⟨v.1,a,z⟩

end SharpPeriods.DeligneCurvePeriods


end

/-! ## Integral formulas for every algebraic curve pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurvePeriods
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

open DeligneCurveWeights (bare)
def Formula : Prop :=
  (mixed t m 1).W 0=(DeligneCurveWeights.all R 1).ker ∧
  (∀x,x∈(mixed t m 1).W 1 ↔ ∀i,bare R 1 i x∈DeligneCurveWeights.compact R i) ∧
  Nonempty (Presentation R) ∧
  (∀(P:Presentation R) x,x∈(mixed t m 1).F 1 ↔ ∃!v,Represents R P x v)
theorem formula : Formula t m R :=
  ⟨DeligneCurveWeights.W₀ t m R,DeligneCurveWeights.W₁ t m R,⟨presentation R⟩,logarithmic t m R⟩
structure Claims : Prop where
  unconditional : ∀(X D:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    (s:Small X) (i:D⟶X) [IsClosedImmersion i.left],
    Nonempty (Sheets (range (along i))) ∧ ∀R,Formula (curves s) (immersion i) R
theorem verified : Claims := ⟨fun _ _ _ _ _ s i _ =>
  ⟨⟨DeligneCurveSheets.sheets (curves s) (immersion i)⟩,formula (curves s) (immersion i)⟩⟩
end SharpPeriods.DeligneCurvePeriods
