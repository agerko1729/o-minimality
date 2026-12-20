module

public import PeriodBoundaryFiberHodge.Theorem

@[expose] public section

/-!
# A realization of Deligne filtrations in every degree
-/

namespace SharpPeriods.BoundaryCurveSystem

open Set Function Filter Topology CategoryTheory AlgebraicGeometry RelativeBetti GeometricPeriods

set_option autoImplicit false

noncomputable section

/-!
## Pointwise Deligne filtrations on the actual fibers of a scheme pair
-/

section d79flag

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (Point along affine cut specMap inclusion fiber fiberMap)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Wt)
open DeligneCurveDimension (Curves Small curves)
open DeligneClosedSupports (immersion)
open BoundaryRestriction (Link Field Fiber chart Served)
open RelativeBetti.DiscMonodromy (points)
variable {S X Y:Schemes.Space}[LocallyOfFiniteType S.hom][LocallyOfFiniteType X.hom][CompactSpace X.left]
  (p:X⟶S)[IsSeparated p.left](i:Y⟶X)[IsClosedImmersion i.left]

local instance loc (x:Point S):LocallyOfFiniteType (fiber p x).hom:=IntegralChains.of_closed (inclusion p x)
local instance compact (x:Point S):CompactSpace (fiber p x).left:=IntegralChains.compact (inclusion p x)
local instance separated (x:Point S):IsSeparated (fiber p x).hom:=inferInstanceAs (IsSeparated (Limits.pullback.snd p.left x.left))

abbrev Bound (x:Point S):=Small (fiber p x)
abbrev structureAt (x:Point S)(h:Bound p x)(n:ℕ):=DeligneCurves.relative h (fiberMap p x i) n

/-- The value outside the stated dimensional range is never used. -/
def steps (n:ℕ)(b:Bool)(k:ℤ):Field p i n:=fun x=>
  if h:Bound p x then if b then (structureAt p i x h n).F k else (structureAt p i x h n).W k else ⊥

theorem weight (x:Point S)(h:Bound p x)(n:ℕ)(k:ℤ):
    steps p i n false k x=(structureAt p i x h n).W k:=by rw [steps,dite_eq_left h];rfl
theorem hodge (x:Point S)(h:Bound p x)(n:ℕ)(k:ℤ):
    steps p i n true k x=(structureAt p i x h n).F k:=by rw [steps,dite_eq_left h];rfl

variable {p i}{n:ℕ}{B:Schemes.Space}[Smooth B.hom]{P:Pair B}{a:C(Point B,Point S)}
  (L:Link p i n P a){l:ℕ}{w:ℕ→ℤ}(T:System P l w)
abbrev Agrees (x:Point B):=Bound p (a x) ∧ L.Records (steps p i n false) (steps p i n true) T x
def Realizes:Prop:=∃(l:ℕ)(w:ℕ→ℤ)(T:System P l w),(∀x,Agrees L T x) ∧
  ∀d(D:PerversePeriods.Realization P d),Accepted T D ∧ Both T D

theorem exact' (x:Point B):Agrees L T x ↔ ∃h:Bound p (a x),∀k,
    Wt T k x=((structureAt p i (a x) h n).W k).comap (L.dual x).toLinearMap ∧
    T.G k x=((structureAt p i (a x) h n).F k).comap (L.dual x).toLinearMap:=by
  constructor
  · rintro ⟨h,t⟩
    refine ⟨h,fun k=>?_⟩
    rw [←weight,←hodge]
    exact t k
  rintro ⟨h,t⟩
  refine ⟨h,fun k=>?_⟩
  rw [Link.copy,Link.copy,weight _ _ _ h,hodge _ _ _ h]
  exact t k

theorem both {d:ℤ}{D:PerversePeriods.Realization P d}(u:Accepted T D)
    (t:∀x,Agrees L T x)(h:Realizes L):Both T D:=by
  obtain ⟨_,_,V,r,v⟩:=h
  obtain ⟨v,e⟩:=v d D
  refine (BoundaryIndex.both u v ?_).mpr e
  exact ⟨funext fun k=>funext fun x=>((t x).2 k).1.trans ((r x).2 k).1.symm,
    funext fun k=>funext fun x=>((t x).2 k).2.trans ((r x).2 k).2.symm⟩

end d79flag

/-!
## Degree zero and the higher vanishing degrees
-/

section d79zero

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (Point along affine cut specMap inclusion fiber fiberMap)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Wt)
open DeligneCurveDimension (Curves Small curves)
open DeligneClosedSupports (immersion)
open BoundaryRestriction (Link Field Fiber chart Served)
open RelativeBetti.DiscMonodromy (points)
variable {S X Y:Schemes.Space}[LocallyOfFiniteType S.hom][LocallyOfFiniteType X.hom][CompactSpace X.left]
  (p:X⟶S)[IsSeparated p.left](i:Y⟶X)[IsClosedImmersion i.left]
attribute [local instance] loc compact separated
variable {p i}{n:ℕ}{B:Schemes.Space}[Smooth B.hom]{P:Pair B}{a:C(Point B,Point S)}
open DeligneCurveDegrees (trivialStructure)

theorem vanish (L:Link p i n P a)(u:∀x,Bound p (a x))(z:BoundaryDegrees.Trivial P):Realizes L:=by
  obtain ⟨l,w,T,e⟩:=BoundaryDegrees.exists_system P (BoundaryDegrees.pure P z)
  refine ⟨l,w,T,fun x=>⟨u x,fun _=>?_⟩,e⟩
  have:=z x
  exact ⟨Subsingleton.elim ..,Subsingleton.elim ..⟩

theorem trivial (x:Point S)(h:Bound p x):
    structureAt p i x h 0=trivialStructure (structureAt p i x h 0).full:=by
  have u:=DeligneCurves.intrinsic (curves h) (immersion (fiberMap p x i)) 0
  exact DeligneExceptional.zero_type _ u.effective (u.zero rfl)

private theorem stable {M N:Type}[AddCommGroup M][Module ℂ M][AddCommGroup N][Module ℂ N]
    {U:Set M}{Z:Set N}(u:Hodge.Full U)(z:Hodge.Full Z)(v:M≃ₗ[ℂ]N)(k:ℤ):
    (trivialStructure u).W k=((trivialStructure z).W k).comap v.toLinearMap ∧
    (trivialStructure u).F k=((trivialStructure z).F k).comap v.toLinearMap:=by
  rw [(DeligneCurveDegrees.step u k).1,(DeligneCurveDegrees.step u k).2,
    (DeligneCurveDegrees.step z k).1,(DeligneCurveDegrees.step z k).2]
  constructor <;> split_ifs <;> simp

theorem zero (L:Link p i 0 P a)(u:∀x,Bound p (a x))(t:BoundaryDegrees.ConstantZero P):Realizes L:=by
  obtain ⟨T,r,g⟩:=t.2
  refine ⟨_,_,T,fun x=>(exact' L T x).mpr ⟨u x,fun k=>?_⟩,g⟩
  have w:Wt T k x=(DeligneDegreeZero.zero P x).W k:=DeligneSubquotient.original T r x k
  rw [w,r.2.1,trivial (a x) (u x)]
  exact stable _ _ (L.dual x) k

end d79zero

/-!
## A realization of Deligne filtrations in every degree
-/

section d79aff

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (Point affine cut along specMap)
open BoundaryAffine (map site)
open BoundaryAffine.Fiber (Q quot homeo)
open MarkedScheme (Pt)
open DeligneRationalCurves (locus Points)
open BoundaryRelative (Ready Closed intrinsic)
open BoundaryPointBranches (At Ordinary Good)
open BoundaryRestriction (Link Field Fiber chart Served)
open RelativeBetti.DiscMonodromy (points)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Wt)
open BoundaryDeligne (Structure Functorial)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {A R:Type}[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]

open BoundaryDegrees (All)
open BoundaryDeleting (Stable)
variable {S:Schemes.Space}[Smooth S.hom][CompactSpace S.left](R)(I:Ideal R)(g:S⟶affine A)
local notation "π" => map A R
local notation "j" => cut I

def Concludes:Prop:=∃v:Stable R g I,∀n,Realizes (chart π j n g v) ∧ (2≤n→BoundaryDegrees.Trivial (BoundaryDegrees.pair R g I v n))
def Qualifies (x:Pt A):Prop:=Bound π x ∧ At A R I x
omit [Algebra.FiniteType ℂ A] in
theorem ordinary (x:Pt A)(c:Ordinary (⊤:Ideal (Q R x))):Qualifies R I x:=
  ⟨BoundaryFiberHodge.dimension R x c,fun r t _=>(BoundaryPointBranches.ordinary _).mpr c r t
    (fun e=>t.isPrime.ne_top (top_unique e))⟩

theorem first (u:∀x:Point S,Bound π (along g x))(v:Stable R g I)
    (T:BoundaryDeleting.System R g I v)(h:BoundaryIntrinsic.Canonical R g I v T):
    ∀x,Agrees (chart π j 1 g v) T x:=by
  intro x
  refine (exact' _ _ _).mpr ⟨u x,fun k=>?_⟩
  have e:(site R g I x).marking=BoundaryRecognition.mark R I (along g x):=BoundaryIntrinsic.marking R g I x
  have t:Ready (BoundaryRecognition.mark R I (along g x)):=e ▸ (h x).choose
  obtain ⟨w,f⟩:=BoundaryFiberHodge.exact' R I (along g x) (u x) t k
  have l:=(BoundaryRecognition.recorded R I g v x T h) k
  exact ⟨l.1.trans (congrArg (Submodule.comap _) w.symm),l.2.trans (congrArg (Submodule.comap _) f.symm)⟩

theorem conclude (u:∀x:Point S,Bound π (along g x))(c:All R g I):Concludes R I g:=by
  obtain ⟨v,T,h,t,r⟩:=c
  refine ⟨v,fun n=>⟨?_,(r n).2.2⟩⟩
  match n with
  | 0=>exact zero _ u ((r 0).2.1 (by omega))
  | 1=>exact ⟨_,_,T,first R I g u v T t,h⟩
  | z+2=>exact vanish _ u ((r _).2.2 (by omega))

end d79aff

end
end SharpPeriods.BoundaryCurveSystem
