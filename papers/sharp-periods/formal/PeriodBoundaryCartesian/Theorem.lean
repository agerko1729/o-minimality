module

public import PeriodBoundaryCartesian.Transfer

@[expose] public section

/-!
# The induced map on cohomology reads through the original fiber
-/

namespace SharpPeriods.BoundaryCartesian

open Set Function Filter Topology CategoryTheory AlgebraicGeometry GeometricPeriods RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## Change of presentation after any common smooth base change
-/

section d80base

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (Point along affine cut specMap inclusion fiber fiberMap)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Wt)
open DeligneCurveDimension (Curves Small curves)
open DeligneClosedSupports (immersion)
open BoundaryRestriction (Link Field Fiber chart Served)
open RelativeBetti.DiscMonodromy (points)
open BoundaryCurveSystem (Bound structureAt steps Agrees Realizes)
open Schemes (fiberLift pr₁ pr₂ pullMap actual)
open BoundaryDeleting (through through_left through_right)
open BoundaryAffine (bijective)
variable {S X Y B E H:Schemes.Space}
  (p:X⟶S)(i:Y⟶X)(q:E⟶B)(j:H⟶E)(g:B⟶S)
variable [LocallyOfFiniteType S.hom][LocallyOfFiniteType B.hom]
  [LocallyOfFiniteType X.hom][LocallyOfFiniteType E.hom][CompactSpace X.left][CompactSpace E.left]
  [IsSeparated p.left][IsSeparated q.left][IsClosedImmersion i.left][IsClosedImmersion j.left]
attribute [local instance] BoundaryCurveSystem.loc BoundaryCurveSystem.compact BoundaryCurveSystem.separated

omit [LocallyOfFiniteType S.hom][LocallyOfFiniteType B.hom]
 [LocallyOfFiniteType X.hom][LocallyOfFiniteType E.hom][CompactSpace X.left][CompactSpace E.left]
 [IsSeparated p.left][IsSeparated q.left][IsClosedImmersion i.left][IsClosedImmersion j.left]
namespace Cartesian
variable {p i q j g} (C:Cartesian p i q j g) {D:Schemes.Space}(f:D⟶B)
local notation "G" => f≫g
local notation "d" => through C.f p q g f C.square
local notation "zp" => pr₂ p G
local notation "zq" => pr₂ q f
local notation "mp" => pullMap p G i
local notation "mq" => pullMap q f j

theorem base:d≫zp=zq:=through_right ..
theorem projects:d≫pr₁ p G=pr₁ q f≫C.f:=through_left ..

theorem full':range (along mq)=along d ⁻¹' range (along mp):=by
  ext a
  change a∈range (along mq) ↔ along d a∈range (along mp)
  rw [BoundaryAffine.relative,BoundaryAffine.relative,C.full]
  have b:=congrArg (fun s=>along s a) (C.projects f)
  rw [Schemes.along_comp d _,Schemes.along_comp (pr₁ q f) _,comp_apply,comp_apply] at b
  rw [b];rfl

theorem align (x:Point D):along g (along f x)=along G x:=congrFun (Schemes.along_comp f g).symm x

variable [Smooth D.hom][CompactSpace D.left][IsSeparated D.hom]
    (k:ℕ)(u:BoundaryRestriction.Stable p i (f≫g))(v:BoundaryRestriction.Stable q j f)
local notation "P" => BoundaryRestriction.pair p i k G u
local notation "Q" => BoundaryRestriction.pair q j k f v
open BoundaryExcision (Change)

def change:Change P Q:=by
  let m:(Q).X⟶(P).X:=d
  have :UniversallyClosed m.left:=inferInstanceAs (UniversallyClosed (d).left)
  exact Change.ofScheme m (C.base f) (C.full' f) (fun y _=>(bijective d).existsUnique y)

def comparison:BoundaryExcision.Comparison P Q:=by
  have :IsSeparated (P).X.hom:=by
    change IsSeparated (Schemes.pull p G).hom
    rw [←(zp).w];infer_instance
  have :IsSeparated (Q).X.hom:=by
    change IsSeparated (Schemes.pull q f).hom
    rw [←(zq).w];infer_instance
  exact (C.change f k u v).comparison rfl
end Cartesian

end d80base

/-!
## Identification of both maps of relative topological pairs
-/

section d80int

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (Point along affine cut specMap inclusion fiber fiberMap)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Wt)
open DeligneCurveDimension (Curves Small curves)
open DeligneClosedSupports (immersion)
open BoundaryRestriction (Link Field Fiber chart Served)
open RelativeBetti.DiscMonodromy (points)
open BoundaryCurveSystem (Bound structureAt steps Agrees Realizes)
open Schemes (fiberLift pr₁ pr₂ pullMap actual)
open BoundaryDeleting (through through_left through_right)
open BoundaryAffine (bijective)
variable {S X Y B E H:Schemes.Space}
  (p:X⟶S)(i:Y⟶X)(q:E⟶B)(j:H⟶E)(g:B⟶S)
variable [LocallyOfFiniteType S.hom][LocallyOfFiniteType B.hom]
  [LocallyOfFiniteType X.hom][LocallyOfFiniteType E.hom][CompactSpace X.left][CompactSpace E.left]
  [IsSeparated p.left][IsSeparated q.left][IsClosedImmersion i.left][IsClosedImmersion j.left]
attribute [local instance] BoundaryCurveSystem.loc BoundaryCurveSystem.compact BoundaryCurveSystem.separated

namespace Cartesian
variable {p i q j g} (C:Cartesian p i q j g) {D:Schemes.Space}(f:D⟶B)
local notation "G" => f≫g
local notation "d" => through C.f p q g f C.square
local notation "zp" => pr₂ p G
local notation "zq" => pr₂ q f
local notation "mp" => pullMap p G i
local notation "mq" => pullMap q f j
variable [Smooth D.hom][CompactSpace D.left][IsSeparated D.hom]
    (k:ℕ)(u:BoundaryRestriction.Stable p i (f≫g))(v:BoundaryRestriction.Stable q j f)
local notation "P" => BoundaryRestriction.pair p i k G u
local notation "Q" => BoundaryRestriction.pair q j k f v
open BoundaryExcision (Change)
variable (x:Point D)
open Schemes (pointIso geometric fiberHomeo)
local notation "L" => chart p i k G u
local notation "M" => chart q j k f v
local notation "a" => Change.arrow (change C f k u v)
local notation "cross" => arrow C (along f x) (along G x) (align (g:=g) f x)
local notation "A" => Schemes.BaseChange.iso (geometric p i G) x
local notation "B'" => Schemes.BaseChange.iso (geometric q j f) x
local notation "r" => pointIso p i (along G x)
local notation "s" => pointIso q j (along f x)
local notation "N" => comparison C f k u v

omit [IsSeparated p.left][IsSeparated q.left][IsSeparated D.hom]
theorem inter:(a).map x≫(A).hom≫(r).inv=(B').hom≫(s).inv≫cross:=by
  apply Cycles.Transport.pair_ext
  ext z : 1
  apply Schemes.along_inj (inclusion p (along G x))
  let w:=(fiberHomeo q (along f x)).symm (((B').hom.right) z)
  let w':=(fiberHomeo p (along G x)).symm (((A).hom.right) ((a).f x z))
  change along (inclusion p (along G x)) w'=along (inclusion p (along G x)) (along (C.lift _ _ (align f x)) w)
  rw [C.point]
  have h:along (inclusion p (along G x)) w'=along (pr₁ p G) (along d z.val):=
    congrArg Subtype.val ((fiberHomeo p (along G x)).apply_symm_apply _)
  have h':along (inclusion q (along f x)) w=along (pr₁ q f) z.val:=
    congrArg Subtype.val ((fiberHomeo q (along f x)).apply_symm_apply _)
  rw [h,h']
  have t:=congrArg (fun m=>along m z.val) (C.projects f)
  exact (congrFun (Schemes.along_comp d _) _).symm.trans (t.trans (congrFun (Schemes.along_comp _ C.f) _))

theorem square':(a).pair x≫(pointIso zp mp x).hom≫(A).hom≫(r).inv=
    (pointIso zq mq x).hom≫(B').hom≫(s).inv≫cross:=by
  change ((pointIso zq mq x).hom≫(a).map x≫(pointIso zp mp x).inv)≫_≫_≫_ = _
  erw [Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,C.inter f k u v x]
end Cartesian

end d80int

/-!
## The induced map on cohomology reads through the original fiber
-/

section d80eq

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (Point along affine cut specMap inclusion fiber fiberMap)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Wt)
open DeligneCurveDimension (Curves Small curves)
open DeligneClosedSupports (immersion)
open BoundaryRestriction (Link Field Fiber chart Served)
open RelativeBetti.DiscMonodromy (points)
open BoundaryCurveSystem (Bound structureAt steps Agrees Realizes)
open Schemes (fiberLift pr₁ pr₂ pullMap actual)
open BoundaryDeleting (through through_left through_right)
open BoundaryAffine (bijective)
variable {S X Y B E H:Schemes.Space}
  (p:X⟶S)(i:Y⟶X)(q:E⟶B)(j:H⟶E)(g:B⟶S)
variable [LocallyOfFiniteType S.hom][LocallyOfFiniteType B.hom]
  [LocallyOfFiniteType X.hom][LocallyOfFiniteType E.hom][CompactSpace X.left][CompactSpace E.left]
  [IsSeparated p.left][IsSeparated q.left][IsClosedImmersion i.left][IsClosedImmersion j.left]
attribute [local instance] BoundaryCurveSystem.loc BoundaryCurveSystem.compact BoundaryCurveSystem.separated

namespace Cartesian
variable {p i q j g} (C:Cartesian p i q j g) {D:Schemes.Space}(f:D⟶B)
local notation "G" => f≫g
local notation "d" => through C.f p q g f C.square
local notation "zp" => pr₂ p G
local notation "zq" => pr₂ q f
local notation "mp" => pullMap p G i
local notation "mq" => pullMap q f j
variable [Smooth D.hom][CompactSpace D.left][IsSeparated D.hom]
    (k:ℕ)(u:BoundaryRestriction.Stable p i (f≫g))(v:BoundaryRestriction.Stable q j f)
local notation "P" => BoundaryRestriction.pair p i k G u
local notation "Q" => BoundaryRestriction.pair q j k f v
open BoundaryExcision (Change)
variable (x:Point D)
open Schemes (pointIso geometric fiberHomeo)
local notation "L" => chart p i k G u
local notation "M" => chart q j k f v
local notation "a" => Change.arrow (change C f k u v)
local notation "cross" => arrow C (along f x) (along G x) (align (g:=g) f x)
local notation "A" => Schemes.BaseChange.iso (geometric p i G) x
local notation "B'" => Schemes.BaseChange.iso (geometric q j f) x
local notation "r" => pointIso p i (along G x)
local notation "s" => pointIso q j (along f x)
local notation "N" => comparison C f k u v

open Cycles
private theorem compound {X₀ X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃:TopPair.{0}}
    (a₀:X₀⟶X₁)(b₀:X₁⟶X₂)(c₀:X₂⟶X₃)(d₀:X₃⟶X₄)
    (a₁:X₀⟶Y₁)(b₁:Y₁⟶Y₂)(c₁:Y₂⟶Y₃)(d₁:Y₃⟶X₄)
    (t:a₀≫b₀≫c₀≫d₀=a₁≫b₁≫c₁≫d₁)(w:Cohomology X₄ k):
    pull k a₀ (pull k b₀ (pull k c₀ (pull k d₀ w)))=
      pull k a₁ (pull k b₁ (pull k c₁ (pull k d₁ w))):=by
  simp only [←BettiModel.compound,t]

theorem reads:Reads L M N C (align (g:=g) f):=by
  intro x w
  apply ((M).dual x).symm.injective
  let t:=(L).dual x ((N).e x w)
  have h:((N).e x).symm (((L).dual x).symm t)=((M).dual x).symm (pull k (C.arrow _ _ (align f x)) t):=
    compound k _ _ _ _ _ _ _ _ (C.square' f k u v x) t
  exact h.symm.trans (by dsimp only [t];rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply])

include C in
theorem transfers (h:Realizes M):Realizes L:=transfer L M N C _ (C.reads f k u v) h
end Cartesian

def Claims:Prop:=∀{S X Y B E H D:Schemes.Space}
    (p:X⟶S)(i:Y⟶X)(q:E⟶B)(j:H⟶E)(g:B⟶S)(C:Cartesian p i q j g)
    [LocallyOfFiniteType S.hom][LocallyOfFiniteType B.hom]
    [LocallyOfFiniteType X.hom][LocallyOfFiniteType E.hom][CompactSpace X.left][CompactSpace E.left]
    [IsSeparated p.left][IsSeparated q.left][IsClosedImmersion i.left][IsClosedImmersion j.left]
    [Smooth D.hom][CompactSpace D.left][IsSeparated D.hom](f:D⟶B)
    (k:ℕ)(u:BoundaryRestriction.Stable p i (f≫g))(v:BoundaryRestriction.Stable q j f),
    Reads (chart p i k (f≫g) u) (chart q j k f v) (C.comparison f k u v) C (Cartesian.align f) ∧
    (Realizes (chart q j k f v) → Realizes (chart p i k (f≫g) u))

theorem verified:Claims:=fun _ _ _ _ _ C _ _ _ _ _ _ _ _ _ _ _ _ _ f k u v=>
  ⟨C.reads f k u v,C.transfers f k u v⟩

end d80eq

end
end SharpPeriods.BoundaryCartesian
