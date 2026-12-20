module

public import PeriodBoundaryCurves.Fibers

@[expose] public section

/-!
# The geometric variation realizes every compatible intrinsic fiber filtration
-/

namespace SharpPeriods.BoundaryCurves

open Set Function Filter Topology CategoryTheory AlgebraicGeometry RelativeBetti

set_option autoImplicit false

noncomputable section

open scoped Classical AlgebraicGeometry Schemes AffineRings
open DeligneKummer
open MarkedScheme (model read Pt)
open Schemes (affine Point)
variable {B:Type}[CommRing B][Algebra ℂ B][Smooth (affine B).hom]{n m:ℕ}{P:Poles B n}(M:Marks P m)
  {X Y:Schemes.Space}(p:X⟶affine B)(i:Y⟶X)
variable [LocallyOfFiniteType X.hom][CompactSpace X.left][IsClosedImmersion i.left]
  (q:Cover M p i)

open DeligneRationalCurves (Chart intrinsic)
variable (x:Pt B){R:Type}[CommRing R][Algebra ℂ R](C:AffineModel q x R)(E:Chart R)

theorem project (Z:Submodule ℂ ((model M).V x)) :
    Z.map (q.field 1 x)=(Z.map (read M x).toLinearMap).map ((map M p i q).field x) := by
  ext v
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,⟨a,ha,rfl⟩,value M p i q x a⟩
  rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
  exact ⟨a,ha,(value M p i q x a).symm⟩

def Agrees := ∀k:ℤ,
    ((intrinsic E C.large.finite).W k).map C.compare.toLinearMap=
      AdmissibleGraded.level (BoundaryMixed.weights (system M p i q) x) MarkedWeights.centers k ∧
    ((intrinsic E C.large.finite).F k).map C.compare.toLinearMap=(system M p i q).G k x

theorem agrees : Agrees M p i q x C E:=by
  intro k
  obtain ⟨a,b⟩:=C.filters E k
  obtain ⟨c,d⟩:=MarkedVariation.filters M x k
  obtain ⟨e,f⟩:=(quotient M p i q).fibers x k
  exact ⟨((a.trans (project M p i q x _)).trans (congrArg _ c)).trans e,
    ((b.trans (project M p i q x _)).trans (congrArg _ d)).trans f⟩

structure Result : Prop where
  topological : BoundaryPinching.Result q
  geometrical : ∀ (d s:ℤ)(D:PerversePeriods.Realization (MarkedScheme.pair M) d)
    (E:PerversePeriods.Realization (pair M p i q) s),
      (quotient M p i q).ImageResult D E ∧ MixedFlags.Accepted (system M p i q) E ∧
        BoundaryMixed.Both (system M p i q) E
  pinching : ∀x,Agrees M p i q x (pinched q x) (DeligneRationalCurves.chart (normalized q x))
  canonical : ∀x (R:Type)[CommRing R][Algebra ℂ R](C:AffineModel q x R)(E:Chart R),Agrees M p i q x C E

theorem result : Result M p i q where
  topological:=BoundaryPinching.result q
  geometrical _ _ D E:=⟨(quotient M p i q).image D E,admissible M p i q E⟩
  pinching _:=agrees M p i q _ _ _
  canonical _ _ _ _ C E:=agrees M p i q _ C E

def Claims : Prop := ∀(B:Type)[CommRing B][Algebra ℂ B][Smooth (affine B).hom]
    (n m:ℕ)(P:Poles B n)(M:Marks P m)(X Y:Schemes.Space)
    [LocallyOfFiniteType X.hom][CompactSpace X.left](p:X⟶affine B)(i:Y⟶X)[IsClosedImmersion i.left],
    (∀R:Presentation M p i,Result M p i R.cover) ∧ ∀q:Cover M p i,Result M p i q

theorem verified : Claims := by
  intro _ _ _ _ _ _ _ M _ _ _ _ p i _
  exact ⟨fun R=>result M p i R.cover,result M p i⟩

end
end SharpPeriods.BoundaryCurves
