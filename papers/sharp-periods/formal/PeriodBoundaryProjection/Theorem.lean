module

public import PeriodBoundaryProjection.Descent

@[expose] public section

/-!
# Rectangular comparisons and the two-step freeness criterion
-/

namespace SharpPeriods.BoundaryProjection

open Set Function Filter Topology Matrix CategoryTheory AlgebraicGeometry GeometricPeriods

set_option autoImplicit false

noncomputable section

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy (forms cycles)
open MixedComparison (V)
open HodgeWeights (Flag)
open Schemes (Point)
variable {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}

open Hodge (Vec CoverFrame upper)
namespace Map
variable (f:Map P Q) {d s:ℤ}{D:PerversePeriods.Realization P d}{E:PerversePeriods.Realization Q s}
  {c:ℝ}(u:BoundaryInvariance.Frame D c)(v:BoundaryInvariance.Frame E c)

def Compares (a:MatrixOf u v) := f.Connects u v a ∧ (f.Onto → Surjective a) ∧
  ∀(e:ℕ)(he:0<e)(I:Set ℚ),BoundaryLattice.Separate I →
    ∀(U:u.Chart he I)(Y:v.Chart he I),
      Inter a U.B Y.B ∧
      (∀z∈BoundaryDisc.puncture (c/e),u.Actual U (fun x=>(f.field x).ker) z=a.ker ∧
        ∀A:Flag P,(u.Actual U A z).map a=v.Actual Y (f.sub A) z) ∧
      ∀A:Flag P,HodgeFlags.Step D.image A → HodgeFlags.Step E.image (f.sub A) →
        (u.Limit U A).map a≤v.Limit Y (f.sub A) ∧
        ((u.Limit U A).map a=v.Limit Y (f.sub A) ↔
          BoundarySpaces.StableDimension (u.Actual U A) (fun _=>a.ker) (u.Limit U A) a.ker) ∧
        (Hodge.Parallel P.germs (fun x w=>w∈A x) → (u.Limit U A).map a=v.Limit Y (f.sub A))

theorem comparison (ht:Relates u v) : ∃!a:MatrixOf u v,f.Compares u v a := by
  obtain ⟨a,h,k⟩:=f.identify u v ht
  refine ⟨a,⟨h,h.onto _ _ _,fun _ _ _ hs U Y=>?_⟩,fun b hb=>k b hb.1⟩
  exact ⟨f.intertwines u v U Y h hs,fun _ hz=>⟨f.kernel u v U Y h hs hz,fun A=>f.fibers u v U Y h hs A hz⟩,
    fun _ hd hg=>⟨f.central u v U Y h hs hd hg,f.exact_limit u v U Y h hs hd hg,f.flat_limit u v U Y h hs hd hg⟩⟩
end Map

open AdmissibleBetti (Filtration Weights)
open RelativeBetti.Monodromy (punctured)

def Claims : Prop := ∀(S:Schemes.Space)[Smooth S.hom](P Q:Pair S)(f:Map P Q),
  (∀(l:ℕ)(W:Filtration P l)(k:Fin l→ℤ)(w:Weights W k),f.Integral → f.Onto →
    ∃v:Weights (f.weight W) k,TateVariation.Bounded w → TateVariation.Bounded v) ∧
  ∀(d s:ℤ)(D:PerversePeriods.Realization P d)(E:PerversePeriods.Realization Q s),
    (∃!m:D.image.M⟶E.image.M,f.Reads D.image E.image m ∧ RationalMorphism.Flat E.image.F D.image.F m) ∧
    (∀A:Flag P,HodgeFlags.Step D.image A → MixedFlags.Constant (f.sub A) → HodgeFlags.Step E.image (f.sub A)) ∧
    (∀(c:ℝ)(u:BoundaryInvariance.Frame D c)(v:BoundaryInvariance.Frame E c),Map.Relates u v →
      ∃!a:Map.MatrixOf u v,f.Compares u v a) ∧
    ∀(l:ℕ)(k:ℕ→ℤ)(T:MixedFlags.System P l k)(U:MixedFlags.System Q l k),
      MixedFlags.Accepted T D → MixedFlags.Accepted U E → f.Projects T U →
        ∀(c:ℝ)(g:C(punctured c,Point S)),BoundaryMixed.C1 T D g → BoundaryMixed.C1 U E g

theorem verified : Claims := by
  intro _ _ _ _ f
  refine ⟨fun _ _ _ w hi ho=>⟨f.weights w hi ho,f.bounded w _⟩,fun _ _ D E=>?_⟩
  exact ⟨f.algebraic D E,fun _=>f.step D E,fun _ u v=>f.comparison u v,fun _ _ T U hd hg hp _=>f.C1 T U hd hg hp⟩

end
end SharpPeriods.BoundaryProjection
