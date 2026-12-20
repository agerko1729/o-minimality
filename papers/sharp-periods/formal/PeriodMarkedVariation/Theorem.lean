module

public import PeriodMarkedVariation.Arithmetic

@[expose] public section

/-!
# Canonical logarithmic and weight steps on the moving affine pair
-/

noncomputable section

namespace SharpPeriods.MarkedVariation

open Set Function CategoryTheory AlgebraicGeometry DeligneKummer
open MarkedScheme
open Schemes (affine Point Character affineHomeo specMap)
open scoped Classical Schemes AffineRings Topology
set_option autoImplicit false

variable {B : Type} [CommRing B] [Algebra ℂ B] {n m : ℕ} {P : Poles B n} (M : Marks P m)
variable [Smooth (affine B).hom]


variable (x : Pt B)
attribute [local instance] finite_base

structure Result : Prop where
  grades : DeligneTate.graded (mixed M x 0) ∧
    ∀ i,FiniteHodge.Positive (TateVariation.full (MarkedScheme.weights M) i x) (((system M).graded.H x i).B)
  compatible : (∀ i,(system M).W i x=W M x i) ∧ ∀ p,(system M).G p x=(mixed M x 0).F p
  weight : ∀ k,(mixed M x 0).W k=AdmissibleGraded.level (W M x) MarkedWeights.centers k
  identifies : ∀ i,
    ((DeligneLineHodge.mixed ((model M).distinct x)).W i).map (read M x).toLinearMap=(mixed M x 0).W i ∧
    ((DeligneLineHodge.mixed ((model M).distinct x)).F i).map (read M x).toLinearMap=(mixed M x 0).F i
  weight_zero : ∀ v : V M x,v∈bottom M x ↔
    ∀ p : PathCocycles.Arc (MarkedLine.Line ((model M).a x)), ∀ hp : p 1=p 0,
      ((read M x).symm v) (DeligneLineHodge.cycle (b:=(model M).b x) p hp)=0
  logarithmic : upper M x=Submodule.span ℂ (range (unit M x))
  rational : RationalHodge.Rational ((pair M).lattice.carrier x) (upper M x) ↔
    ∀ j i,DeligneLineExtension.Torsion (atPt x (M.ratio i j:B))
  period : ∀ (E : (DeligneLine.D M).Presentation) (v : DeligneLine.V B m n)
    (z : ((DeligneLine.D M).bundle.fiber (atPt x)).Betti 1),
    AlgebraicBundlePeriod.period _ E (atPt x) 1 (DeligneLine.entry M v) z=
      ((frame M x).equivFun.symm (atPt x ∘ v)) (cycles M x z)

theorem result : Result M x where
  grades := ⟨graded M x 0,fun i => polarized M i x⟩
  compatible := ⟨fun _ => rfl,fun p => (hodge M x p).symm⟩
  weight := weights M x 0
  identifies := filters M x
  weight_zero := loops M x
  logarithmic := logarithms M x
  rational := splits M x
  period := period M x

def Claims : Prop :=
  ∀ {B : Type} [CommRing B] [Algebra ℂ B] [Smooth (affine B).hom]
    {n m : ℕ} {P : Poles B n} (M : Marks P m),Nonempty (DeligneLine.D M).Presentation ∧ ∀ x,Result M x

theorem verified : Claims := fun M => ⟨⟨presentation M⟩,result M⟩


end SharpPeriods.MarkedVariation
