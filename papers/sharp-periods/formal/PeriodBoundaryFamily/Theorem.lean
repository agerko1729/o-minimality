module

public import PeriodBoundaryFamily.Marked

@[expose] public section

/-!
# Admissibility for the affine schemes obtained by identifying moving sections
-/

namespace SharpPeriods.BoundaryFamily

open Set Function Filter Topology CategoryTheory AlgebraicGeometry DeligneKummer

set_option autoImplicit false

noncomputable section

open scoped Classical
variable {B:Type}[CommRing B]{n m:ℕ}{P:Poles B n}(M:Marks P m)
  {ι:Type}(p:Fin (m+1)→ι)

theorem flat : Module.Flat B (Ring M p):=by
  have:=P.smooth
  have:=Algebra.Smooth.flat B P.Ring
  exact Module.Flat.of_retract (Ring M p).val.toLinearMap (retract M p)
    (LinearMap.ext (split M p))


open scoped Schemes AlgebraicGeometry AffineRings
open Schemes (affine specMap along Character)
open MarkedScheme (Pt atPt base coord model)
variable [Algebra ℂ B]
open DeligneLineBase (move poles marks)
variable (x:Character B)

theorem smooth_iff : Algebra.FormallySmooth ℂ (Fiber M p x) ↔ Injective p:=by
  constructor
  · intro h i j e
    by_contra d
    exact DelignePinchedCurves.singular _ p d e h
  intro h
  have surj:Surjective (Fiber M p x).val:=fun u=>⟨⟨u,(DelignePinchedCurves.mem _ _ _).mpr
    (fun i j e=>congrArg ((marks x M).eval u) (h e))⟩,rfl⟩
  have:=(poles P x).smooth
  exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofBijective (Fiber M p x).val ⟨Subtype.val_injective,surj⟩).symm

variable (s:Set ι)
structure SpecialFiber : Prop where
  curve : IsPullback (specMap (reduce M p x)).left (affine (Fiber M p x)).hom
    (projection M p).left (specMap x).left
  marking : IsPullback (specMap (selectedMap M p x s)).left (Schemes.cut (fixed M p x s)).left
    (relative M p s).left (specMap (reduce M p x)).left
  smooth : Algebra.FormallySmooth ℂ (Fiber M p x) ↔ Injective p

variable [Smooth (affine B).hom]
structure Result : Prop where
  flat : Module.Flat B (Ring M p)
  fibers : ∀z:Character B,SpecialFiber M p z s
  periods : BoundaryCurves.Result M _ _ (cover M p s)
  marks : ∀z:Pt B,(actual M p s z).V=DeligneRationalCurves.locus (J M p s z)
  intrinsic : ∀(z:Pt B)(E:DeligneRationalCurves.Chart (R M p z)),
    BoundaryCurves.Agrees M _ _ (cover M p s) z (actual M p s z) E

theorem result : Result M p s where
  flat:=flat M p
  fibers z:=⟨square M p z,selected_square M p z s,smooth_iff M p z⟩
  periods:=BoundaryCurves.result _ _ _ _
  marks z:=locus M p s z
  intrinsic _ _:=BoundaryCurves.agrees _ _ _ _ _ _ _

def Claims : Prop:=∀ (B:Type)[CommRing B][Algebra ℂ B][Smooth (affine B).hom]
  (n m:ℕ)(P:Poles B n)(M:Marks P m)(ι:Type)(p:Fin (m+1)→ι)(s:Set ι),Result M p s

theorem verified : Claims:=fun _ _ _ _ _ _ _ M _ p s=>result M p s

end
end SharpPeriods.BoundaryFamily
