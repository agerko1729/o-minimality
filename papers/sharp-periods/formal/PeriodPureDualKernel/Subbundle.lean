module

public import PeriodPureDualKernel.Matrix

@[expose] public section

/-! # Kernels of regular matrices of full row rank -/

noncomputable section
open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureDualKernel
open Schemes (Space Point)
open GeometricPeriods (Pair Image)
open AlgebraicBundle (Op)
open DeligneStrata (Structure)
open DeligneSystems (travel)
open PureFamilies (Dual Pairs)
open CompactRows (Motion High Move Flat atDisc)
open ProperPrimitives (route)
open BoundaryInvariance (Frame)
open MixedComparison (V)
open RegularSections (Sect)
open Hodge (Vec)
open Matrix
open scoped Schemes AffineRings

open RationalEtale (Pt)
variable {S:Space}[Smooth S.hom]{Q:Pair S}{m:ℕ}
  (a:∀s:Point S,V Q s→ₗ[ℂ]Vec m)(D:Image Q)(C:AlgebraicBundle.Chart D.M)

abbrev localMap (x:Pt C.ring):Vec C.r→ₗ[ℂ]Vec m:=(a _).comp (BoundaryMixed.read D C x).symm.toLinearMap
def Regular:=∃A:Matrix (Fin m) (Fin C.r) C.ring,∀x:Pt C.ring,A.map x=LinearMap.toMatrix' (localMap a D C x)
abbrev kernel:HodgeWeights.Flag Q:=fun x=>(a x).ker
variable (h:∀x,Surjective (a x))
include h

theorem lifts (k:Regular a D C)(x:Pt C.ring)(v:V Q (Op.point C.U x))(p:v∈kernel a (Op.point C.U x)):
    ∃t∈MixedFlags.sections D (kernel a) C.U.val,MixedFlags.read D (Op.point C.U x) (Op.mem _ _) t=v:=by
  obtain ⟨A,g⟩:=k
  have eq (y:Pt C.ring): (A.map y).mulVec=localMap a D C y:=by
    funext t;rw [g,LinearMap.toMatrix'_mulVec]
  have b:Surjective (A.map x).mulVec:=by
    rw [eq]
    exact (h _).comp (BoundaryMixed.read D C x).symm.surjective
  let w:=BoundaryMixed.read D C x v
  have u:A.map x *ᵥ w=0:=by
    rw [eq]
    change a _ ((BoundaryMixed.read D C x).symm (BoundaryMixed.read D C x v))=0
    rwa [LinearEquiv.symm_apply_apply]
  obtain ⟨t,r,s⟩:=lift x A b w u
  let f:=C.frame.equivFun.symm t
  have j (y:Pt C.ring):BoundaryMixed.read D C y (MixedFlags.read D _ (Op.mem C.U y) f)=y ∘ t:=by
    rw [BoundaryMixed.evaluated,show C.frame.equivFun f=t from C.frame.equivFun.apply_symm_apply _]
    rfl
  refine ⟨f,(MixedFlags.mem _ _).mpr fun y hy=>?_,(BoundaryMixed.read D C x).injective ((j x).trans s)⟩
  obtain ⟨y,rfl⟩:∃q,Op.point C.U q=y:=⟨Op.char C.U hy,Op.point_char C.U hy⟩
  have l:=vector y A t
  rw [r,eq,←j] at l
  change y ∘ (0:Fin m→C.ring)=a _ ((BoundaryMixed.read D C y).symm (BoundaryMixed.read D C y (MixedFlags.read D _ _ f))) at l
  rw [LinearEquiv.symm_apply_apply] at l
  exact l.symm.trans (funext fun _=>map_zero y)

theorem size (x:Point S)(k:Schemes.origin x∈C.U.val):MixedFlags.rank (kernel a) x=C.r-m:=by
  obtain ⟨y,rfl⟩:∃q,Op.point C.U q=x:=⟨Op.char C.U k,Op.point_char C.U k⟩
  have:=RationalHodge.finite (Q.lattice.full (Op.point C.U y))
  have e:=(a (Op.point C.U y)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (h _),finrank_top,(BoundaryMixed.read D C y).finrank_eq,
    Module.finrank_pi,Fintype.card_fin,Module.finrank_pi,Fintype.card_fin] at e
  change m+Module.finrank ℂ (a (Op.point C.U y)).ker=C.r at e
  change Module.finrank ℂ (a (Op.point C.U y)).ker=C.r-m
  omega

theorem step (q:∀C,Regular a D C):HodgeFlags.Step D (kernel a):=by
  have g:(HodgeWeights.fibers D (kernel a)).Covered:=by
    intro s
    obtain ⟨x,_,p⟩:=MixedStalks.specializes s (show s∈⊤ from trivial)
    obtain ⟨C,k⟩:=AlgebraicBundle.neighborhood D.M x
    obtain ⟨y,rfl⟩:∃t,Op.point C.U t=x:=⟨Op.char C.U k,Op.point_char C.U k⟩
    obtain ⟨B,j,r,_⟩:=MixedFlags.choose D (kernel a) C k _ le_rfl (lifts a D C h (q C) y)
    have t:B.Full:=fun z l=>le_of_eq ((size a D C h z (B.k l)).trans ((size a D C h _ k).symm.trans j.symm))
    exact ⟨B.tile t,p.mem_open B.O.val.isOpen r⟩
  exact (HodgeFlags.criterion D _).mpr ⟨_,HodgeWeights.space_eq D _ g⟩

end SharpPeriods.PureDualKernel
