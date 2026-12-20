module

public import PeriodBoundaryRational.Sites

@[expose] public section

/-!
# Canonical comparison on the geometric Betti cohomology
-/

namespace SharpPeriods.BoundaryRational

open Set Function Filter Topology CategoryTheory AlgebraicGeometry GeometricPeriods RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## Comparison of the normalized and small relative pairs
-/

section d39sq

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (affine Point along)
open DeligneKummer (Poles Marks)
open DeligneRationalCurves (Chart Points intrinsic)
open BoundaryPinching.Labeled (small)
variable {S X Y:Schemes.Space}[Smooth S.hom]
  (p:X⟶S)(i:Y⟶X)(y:Point S)
variable {B:Type}[CommRing B][Algebra ℂ B]{n m:ℕ}{P:Poles B n}{M:Marks P m}
  {f:affine B⟶S}
variable {p i}
local notation "b" => Schemes.pr₂ p f
local notation "j" => Schemes.pullMap p f i
variable (q:BoundaryCurves.Cover M (Schemes.pr₂ p f) (Schemes.pullMap p f i))(x:Point (affine B))(H:Site p i (along f x))
namespace Model
variable {q H x}(C:Model (f:=f) (x:=x) q H)
local notation "U" => family b j
local notation "V" => family p i

abbrev large : DeligneRationalCurves.Large H.marking :=
  ⟨_,C.data.normal,fun _ hz=>C.data.large.3 (C.marks.symm ▸ hz)⟩

def lifted : (U).pair x ≅ (V).pair (along f x):=
  (((U).iso x).trans ((Schemes.geometric p i f).iso x)).trans ((V).iso (along f x)).symm

theorem square : q.addMarks.pair x ≫ C.data.enlarged.hom =
    (lifted (p:=p) (i:=i) (f:=f) (x:=x)).hom ≫ H.iso.hom ≫ C.large.arrow:=by
  rw [q.add_eq]
  let R:(U).bundle.fiber x≅(V).bundle.fiber (along f x):=(Schemes.geometric p i f).iso x
  let A:(V).bundle.fiber (along f x)≅DeligneExcision.pair H.marking:=DeligneExcision.iso H.h H.marked
  change _ = (((U).iso x).hom ≫ R.hom) ≫ ((V).iso (along f x)).inv ≫ ((V).iso (along f x)).hom ≫ A.hom ≫ C.large.arrow
  rw [Iso.inv_hom_id_assoc]
  have e (v:(U).bundle.space x): C.data.h v=H.h ((Schemes.geometric p i f).point x v):=
    congrFun (congrArg DFunLike.coe C.coordinates) v
  ext z
  · exact Subtype.ext (e _)
  exact e _

theorem through (u:Cohomology (DeligneNormalizedLine.pair C.data.I) 1):
    q.field 1 x (C.data.normal.compare 1 u)=
      backward 1 (lifted (p:=p) (i:=i) (f:=f) (x:=x)) (H.compare (C.large.push u)):=by
  have ha:C.data.normal.compare 1 u=q.compare 1 x (backward 1 C.data.enlarged u):=by
    change pull 1 C.data.normal.arrow u=_
    rw [←C.data.first]
    exact BettiModel.compound _ _ _ _
  rw [ha,q.projects]
  have hb:=BettiModel.compound (q.addMarks.pair x) C.data.enlarged.hom 1 u
  rw [C.square,BettiModel.compound,BettiModel.compound] at hb
  exact hb.symm

end Model

end d39sq

/-!
## Canonical comparison on the geometric Betti cohomology
-/

section d39push

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (affine Point along)
open DeligneKummer (Poles Marks)
open DeligneRationalCurves (Chart Points intrinsic)
open BoundaryPinching.Labeled (small)
variable {S X Y:Schemes.Space}[Smooth S.hom]
  (p:X⟶S)(i:Y⟶X)(y:Point S)
variable {B:Type}[CommRing B][Algebra ℂ B]{n m:ℕ}{P:Poles B n}{M:Marks P m}
  {f:affine B⟶S}
variable {p i}
local notation "b" => Schemes.pr₂ p f
local notation "j" => Schemes.pullMap p f i
variable (q:BoundaryCurves.Cover M (Schemes.pr₂ p f) (Schemes.pullMap p f i))(x:Point (affine B))(H:Site p i (along f x))
namespace Model
variable {q H x}(C:Model (f:=f) (x:=x) q H)
local notation "U" => family b j
local notation "V" => family p i

variable [Smooth (affine B).hom]
abbrev transfer : (U).V 1 x ≃ₗ[ℂ] (V).V 1 (along f x):=(GeometricStrata.lin p i 1 f x).symm.dualMap
local notation "d" => transfer (p:=p) (i:=i) (f:=f) (x:=x)
theorem transfer_back (u:(V).V 1 (along f x)):d (backward 1 (lifted (p:=p) (i:=i) (f:=f) (x:=x)) u)=u:=by
  apply (d).eq_symm_apply.mp
  let R:(U).bundle.fiber x≅(V).bundle.fiber (along f x):=(Schemes.geometric p i f).iso x
  change pull 1 ((((U).iso x).hom ≫ R.hom) ≫ ((V).iso (along f x)).inv) u=_
  rw [BettiModel.compound,BettiModel.compound]
  rfl

theorem natural (Z:Submodule ℂ ((MarkedScheme.model M).space.V 1 x)):
    (Z.map (q.field 1 x)).map (d).toLinearMap=
      ((DeligneTransport.pull (C.data.normal.compare 1) Z).map C.large.push).map H.compare.toLinearMap:=by
  have e (u):d (q.field 1 x (C.data.normal.compare 1 u))=H.compare (C.large.push u):=by
    rw [C.through,transfer_back]
  ext y
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
    obtain ⟨u,rfl⟩:=(C.data.normal.compare 1).surjective v
    exact ⟨_,⟨u,hv,rfl⟩,(e u).symm⟩
  rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
  exact ⟨_,⟨_,hu,rfl⟩,e u⟩

variable [LocallyOfFiniteType X.hom][CompactSpace X.left][IsClosedImmersion i.left]
local notation "T" => BoundaryCurves.system M b j q
include C in
theorem canonical (A:H.Data)(k:ℤ):
    (AdmissibleGraded.level (BoundaryMixed.weights T x) MarkedWeights.centers k).map (d).toLinearMap=A.W k ∧
    ((T).G k x).map (d).toLinearMap=A.F k:=by
  let Z:=DeligneLineHodge.mixed ((MarkedScheme.model M).distinct x)
  have a: (Z.W k).map (q.field 1 x)= AdmissibleGraded.level (BoundaryMixed.weights T x) MarkedWeights.centers k:=
    (C.data.filters C.site.chart k).1.symm.trans (BoundaryCurves.agrees M b j q x C.data C.site.chart k).1
  have c: (Z.F k).map (q.field 1 x)= (T).G k x:=
    (C.data.filters C.site.chart k).2.symm.trans (BoundaryCurves.agrees M b j q x C.data C.site.chart k).2
  unfold Site.Data.W Site.Data.F
  rw [DeligneRationalCurves.computed A.chart _ C.large]
  exact ⟨(congrArg _ a.symm).trans (C.natural _),(congrArg _ c.symm).trans (C.natural _)⟩

end Model

end d39push

end
end SharpPeriods.BoundaryRational
