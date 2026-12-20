module

public import PeriodCurveVariation.Fibers

@[expose] public section

/-!
# Transport along regular maps of marked families
-/

noncomputable section

namespace SharpPeriods.CurveVariation

open Set Function CategoryTheory AlgebraicGeometry Schemes
open GeometricPeriods (Pair)
open DeligneGeometry (Mixed)
open DeligneStrata (Structure)
open DeligneSystems (Admissible)
open CurveComparisons (Site curve Detected Spanned)
open CurvePullbacks (W F maximal defect structureOf)
open DeligneCurveDimension (Small)
open scoped Classical Schemes Topology
set_option autoImplicit false

open RelativeBetti.Geometric
variable {S:Space} [Smooth S.hom] (P Q:Pair S)

structure Map where
  f : P.X ⟶ Q.X
  commutes : f≫Q.p=P.p
  marks : MapsTo (along f) (range (along P.i)) (range (along Q.i))

variable {P Q}
namespace Map
variable (u : Map P Q)
theorem base (y:Point P.X) : along Q.p (along u.f y)=along P.p y := by
  unfold along;rw [Category.assoc,u.commutes]

def bundled : BoundaryPinching.Arrow P.space Q.space where
  f _ z := ⟨along u.f z.val,(u.base z.val).trans z.prop⟩
  continuous_total := ((continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_along u.f).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  maps _ _ t := u.marks t

def horizontal : BoundaryProjection.Map (first Q) (first P) where
  cycle := u.bundled.push 1
  along γ _ _ t := u.bundled.travels γ 1 t

variable (x:Point S)
def fiber : Schemes.fiber P.p x⟶Schemes.fiber Q.p x :=
  fiberLift Q.p x (inclusion P.p x≫u.f) (by
    rw [Over.comp_left,Category.assoc,←Over.comp_left,u.commutes]
    exact inclusion_fac ..)
theorem square : u.fiber x≫inclusion Q.p x=inclusion P.p x≫u.f := fiberLift_fac ..
theorem apply (y:Point (Schemes.fiber P.p x)) :
    along (inclusion Q.p x) (along (u.fiber x) y)=along u.f (along (inclusion P.p x) y) := by
  unfold along;rw [Category.assoc,square,Category.assoc]

variable [IsSeparated P.p.left] [IsSeparated Q.p.left]
def restrict : (site P x).Map (site Q x) where
  hom := u.fiber x
  marked y h := by
    apply (fiber_mem ..).mpr
    erw [u.apply x y]
    exact u.marks ((fiber_mem ..).mp h)

theorem computes : u.horizontal.field x=(u.restrict x).betti 1 := by
  have h : u.bundled.pair x=DeligneMarked.arrow (u.restrict x).hom (u.restrict x).marked := by
    apply Cycles.Transport.pair_ext
    ext y
    apply (fiberHomeo Q.p x).injective
    change fiberHomeo Q.p x ((fiberHomeo Q.p x).symm _)=fiberHomeo Q.p x (along (u.fiber x) y)
    erw [Homeomorph.apply_symm_apply]
    exact Subtype.ext (u.apply x y).symm
  exact congrArg (RelativeBetti.pull 1) h
end Map


end SharpPeriods.CurveVariation
