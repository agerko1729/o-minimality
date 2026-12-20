module

public import PeriodBoundaryCurveHodge.Theorem

@[expose] public section

/-!
# Every cohomological degree on the actual scheme fiber
-/

namespace SharpPeriods.BoundaryFiberHodge

open Set Function Filter Topology CategoryTheory AlgebraicGeometry RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## The reduction of the actual fiber as a morphism over the complex numbers
-/

section d78map

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (Point affine cut along specMap)
open BoundaryAffine (map site)
open BoundaryAffine.Fiber (Q quot homeo)
open MarkedScheme (Pt)
open DeligneRationalCurves (locus Points)
open BoundaryRelative (Ready Closed intrinsic)
open BoundaryPointBranches (At Good Ordinary)
open BoundaryRestriction (Link Field Fiber chart Served)
open RelativeBetti.DiscMonodromy (points)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Wt)
open BoundaryDeligne (Structure Functorial)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {A R:Type}[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]

open Schemes (inclusion fiber fiberLift fiberMap origin)
open BoundaryRecognition (mark iso coord)
open BoundaryAffine (inc)
open MarkedScheme (atPt)
open DeligneCurveDimension (Curves Small curves)
open DeligneClosedSupports (immersion)
variable (R) (I:Ideal R)(x:Pt A)
local notation "p" => map A R
local notation "j" => cut I
local notation "i" => inclusion p x
local notation "K" => Q R x
local notation "b" => specMap (quot R x)
local notation "Y" => fiber p x
local notation "u" => fiberMap p x j

omit [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R] in
theorem square:(b).left≫(p).left=(affine K).hom≫x.left:=by
  have a:specMap (atPt x)=x:=(Schemes.affineHomeo A).apply_symm_apply x
  have e:b≫p=map ℂ K≫x:=by
    calc
      b≫p=specMap ((quot R x).comp (inc A R)):=(Schemes.spec_comp _ _).symm
      _=specMap ((inc ℂ K).comp (atPt x)):=congrArg specMap (AlgHom.ext (BoundaryAffine.Fiber.constant R x))
      _=map ℂ K≫specMap (atPt x):=Schemes.spec_comp _ _
      _=map ℂ K≫x:=congrArg (fun f=>map ℂ K≫f) a
  exact congrArg Over.Hom.left e

def reduction:affine K⟶Y:=fiberLift p x b (square R x)
local notation "f" => reduction R x
omit [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R] in
theorem comp:f≫i=b:=Schemes.fiberLift_fac ..

instance closed:IsClosedImmersion (f).left:=by
  have :IsClosedImmersion ((f).left≫(i).left):=by
    change IsClosedImmersion (f≫i).left
    rw [comp]
    exact DeligneNormalization.cut_closed _
  exact IsClosedImmersion.of_comp _ (i).left
local instance affineType:LocallyOfFiniteType (Y).hom:=IntegralChains.of_closed i
local instance compact:CompactSpace (Y).left:=IntegralChains.compact i
local instance separated:IsSeparated (Y).hom:=by rw [←(i).w];infer_instance

omit [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R] in
theorem relation (y:Pt K):along i (along f y)=along b y:=
  (congrFun (Schemes.along_comp f i).symm y).trans (congrArg (fun k=>along k y) (comp R x))

omit [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R] in
theorem actual (y:Pt K):Schemes.fiberHomeo p x (along f y)=homeo R x y:=Subtype.ext (relation R x y)

omit [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R] in
theorem onto:Surjective (along f):=by
  intro y
  obtain ⟨z,hz⟩:=(homeo R x).surjective (Schemes.fiberHomeo p x y)
  exact ⟨z,(Schemes.fiberHomeo p x).injective ((actual R x z).trans hz)⟩

omit [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R] in
theorem marked (y:Pt K):y∈mark R I x ↔ along f y∈range (along u):=by
  rw [Schemes.fiber_mem,relation R x]
  exact BoundaryDeleting.inverse (quot R x) I y

end d78map

/-!
## The topological dimension and the integral comparison on the original scheme fiber
-/

section d78iso

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (Point affine cut along specMap)
open BoundaryAffine (map site)
open BoundaryAffine.Fiber (Q quot homeo)
open MarkedScheme (Pt)
open DeligneRationalCurves (locus Points)
open BoundaryRelative (Ready Closed intrinsic)
open BoundaryPointBranches (At Good Ordinary)
open BoundaryRestriction (Link Field Fiber chart Served)
open RelativeBetti.DiscMonodromy (points)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Wt)
open BoundaryDeligne (Structure Functorial)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {A R:Type}[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]

open Schemes (inclusion fiber fiberLift fiberMap origin)
open BoundaryRecognition (mark iso coord)
open BoundaryAffine (inc)
open MarkedScheme (atPt)
open DeligneCurveDimension (Curves Small curves)
open DeligneClosedSupports (immersion)
variable (R) (I:Ideal R)(x:Pt A)
local notation "p" => map A R
local notation "j" => cut I
local notation "i" => inclusion p x
local notation "K" => Q R x
local notation "b" => specMap (quot R x)
local notation "Y" => fiber p x
local notation "u" => fiberMap p x j
attribute [local instance] affineType compact separated
local notation "f" => reduction R x

omit [Algebra.FiniteType ℂ A] in
theorem surjective:Function.Surjective (f).left:=by
  intro y
  by_contra h
  let H:Set (Y).left:=(range (f).left)ᶜ
  have a:IsOpen H:=(f).left.isClosedEmbedding.isClosed_range.isOpen_compl
  have:=LocallyOfFiniteType.jacobsonSpace (Y).hom
  obtain ⟨z,hz,t⟩:=nonempty_inter_closedPoints (show H.Nonempty from ⟨y,h⟩) a.isLocallyClosed
  obtain ⟨u',v⟩:=(Schemes.closedPoints Y).surjective ⟨z,t⟩
  obtain ⟨w,rfl⟩:=onto R x u'
  exact hz ⟨origin w,congrArg Subtype.val v⟩

omit [Algebra.FiniteType ℂ A] in
theorem dimensions:Small Y ↔ Small (affine K):=by
  have e:topologicalKrullDim (affine K).left=topologicalKrullDim (Y).left:=by
    let t:=(f).left.isClosedEmbedding.isEmbedding.toHomeomorphOfSurjective (surjective R x)
    exact le_antisymm t.isInducing.topologicalKrullDim_le t.symm.isInducing.topologicalKrullDim_le
  unfold DeligneCurveDimension.Small
  rw [e]

omit [Algebra.FiniteType ℂ A] in
theorem dimension (e:Ordinary (⊤:Ideal K)):Small Y:=(dimensions R x).mpr (BoundaryCurveHodge.dimension e)

def arrow:=DeligneMarked.arrow f (fun y h=>(marked R I x y).mp h)
omit [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R] in
theorem identifies:arrow R I x=(iso R I x).inv:=by
  apply Cycles.Transport.pair_ext
  ext y
  exact (Schemes.fiberHomeo p x).eq_symm_apply.mpr (actual R x y)

end d78iso

/-!
## The comparison reads Deligne filtrations on the unreduced scheme fiber
-/

section d78flags

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (Point affine cut along specMap)
open BoundaryAffine (map site)
open BoundaryAffine.Fiber (Q quot homeo)
open MarkedScheme (Pt)
open DeligneRationalCurves (locus Points)
open BoundaryRelative (Ready Closed intrinsic)
open BoundaryPointBranches (At Good Ordinary)
open BoundaryRestriction (Link Field Fiber chart Served)
open RelativeBetti.DiscMonodromy (points)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Wt)
open BoundaryDeligne (Structure Functorial)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {A R:Type}[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]

open Schemes (inclusion fiber fiberLift fiberMap origin)
open BoundaryRecognition (mark iso coord)
open BoundaryAffine (inc)
open MarkedScheme (atPt)
open DeligneCurveDimension (Curves Small curves)
open DeligneClosedSupports (immersion)
variable (R) (I:Ideal R)(x:Pt A)
local notation "p" => map A R
local notation "j" => cut I
local notation "i" => inclusion p x
local notation "K" => Q R x
local notation "b" => specMap (quot R x)
local notation "Y" => fiber p x
local notation "u" => fiberMap p x j
attribute [local instance] affineType compact separated
local notation "f" => reduction R x

variable (s:Small (fiber (map A R) x))
abbrev original (n:ℕ):=DeligneCurves.relative s u n
abbrev reduced (n:ℕ):=DeligneCurves.relative ((dimensions R x).mp s) (cut (I.map (quot R x).toRingHom)) n

omit [Algebra.FiniteType ℂ A] in
theorem morphism (n:ℕ):(original R I x s n).Maps (reduced R I x s n) (pull n (iso R I x).inv):=by
  rw [←identifies]
  exact DeligneCurves.natural f s ((dimensions R x).mp s) u (cut (I.map (quot R x).toRingHom)) (fun y h=>(marked R I x y).mp h) n

omit [Algebra.FiniteType ℂ A] in
theorem agrees (n:ℕ)(k:ℤ):
    (original R I x s n).W k=((reduced R I x s n).W k).map (backward n (iso R I x)).toLinearMap ∧
    (original R I x s n).F k=((reduced R I x s n).F k).map (backward n (iso R I x)).toLinearMap:=by
  let q:=backward n (iso R I x)
  have t:∀(L:Submodule ℂ (Cohomology (Schemes.actual p j x) n)),(L.map (pull n (iso R I x).inv)).map q.toLinearMap=L:=by
    intro L
    change (L.map q.symm.toLinearMap).map q.toLinearMap=L
    rw [←Submodule.map_comp,LinearEquiv.comp_symm,Submodule.map_id]
  obtain ⟨d,g⟩:=(morphism R I x s n).identifies q.symm.surjective k
  exact ⟨(t _).symm.trans (congrArg (Submodule.map q.toLinearMap) g),
    (t _).symm.trans (congrArg (Submodule.map q.toLinearMap) d)⟩

omit [Algebra.FiniteType ℂ A] in
theorem exact' (h:Ready (mark R I x))(k:ℤ):
    (original R I x s 1).W k=BoundaryRecognition.steps R I false k x ∧
    (original R I x s 1).F k=BoundaryRecognition.steps R I true k x:=by
  have e:reduced R I x s 1=h.mixed:=BoundaryCurveHodge.identifies _ _ ⟨_,rfl⟩ h
  have hq:=agrees R I x s 1 k
  rw [e] at hq
  exact hq

end d78flags

/-!
## Every cohomological degree on the actual scheme fiber
-/

section d78cert

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (Point affine cut along specMap)
open BoundaryAffine (map site)
open BoundaryAffine.Fiber (Q quot homeo)
open MarkedScheme (Pt)
open DeligneRationalCurves (locus Points)
open BoundaryRelative (Ready Closed intrinsic)
open BoundaryPointBranches (At Good Ordinary)
open BoundaryRestriction (Link Field Fiber chart Served)
open RelativeBetti.DiscMonodromy (points)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Wt)
open BoundaryDeligne (Structure Functorial)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {A R:Type}[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]

open Schemes (inclusion fiber fiberLift fiberMap origin)
open BoundaryRecognition (mark iso coord)
open BoundaryAffine (inc)
open MarkedScheme (atPt)
open DeligneCurveDimension (Curves Small curves)
open DeligneClosedSupports (immersion)
variable (R) (I:Ideal R)(x:Pt A)
local notation "p" => map A R
local notation "j" => cut I
local notation "i" => inclusion p x
local notation "K" => Q R x
local notation "b" => specMap (quot R x)
local notation "Y" => fiber p x
local notation "u" => fiberMap p x j
attribute [local instance] affineType compact separated
local notation "f" => reduction R x

def Result:Prop:=Function.Surjective (f).left ∧
  (Ordinary (⊤:Ideal K)→Small Y) ∧ (Small Y↔Small (affine K)) ∧
  ∀t:Small Y,(∀n k,(original R I x t n).W k=((reduced R I x t n).W k).map (backward n (iso R I x)).toLinearMap ∧
      (original R I x t n).F k=((reduced R I x t n).F k).map (backward n (iso R I x)).toLinearMap) ∧
    (Ready (mark R I x)→∀k,(original R I x t 1).W k=BoundaryRecognition.steps R I false k x ∧
      (original R I x t 1).F k=BoundaryRecognition.steps R I true k x)

omit [Algebra.FiniteType ℂ A] in
theorem result:Result R I x:=⟨surjective R x,dimension R x,dimensions R x,
  fun t=>⟨agrees R I x t,exact' R I x t⟩⟩

def Claims:Prop:=∀{A:Type}(R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] [Algebra.FiniteType ℂ R]
  (I:Ideal R)(x:Pt A),Result R I x

theorem verified:Claims:=@result

end d78cert

end
end SharpPeriods.BoundaryFiberHodge
