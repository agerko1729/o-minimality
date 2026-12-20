module

public import PeriodBoundaryDescent.Generators

@[expose] public section

/-!
# Algebraic descent of a proposed Betti step at every point in a smooth image
-/

namespace SharpPeriods.BoundaryDescent

open Set Function Filter Topology CategoryTheory

set_option autoImplicit false

noncomputable section

/-!
## An algebraic basis of the inverse image and its specialization
-/

section d36across

open AlgebraicGeometry AlgebraicBundle HodgeComparison HodgeBundles GeometricPeriods
open scoped AffineRings Classical Schemes AlgebraicGeometry
open Schemes (Point origin along)
open MixedInverseImage (base dr copied)
open HodgeWeights (Flag Realizes fibers)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{f:X⟶Y}{P:Pair Y}{Q:Pair X}
  (C:GeometricComparison.Compatible P Q f)(D:Image P)(E:Image Q)

def across (x:Point X):Fibre E.M x ≃ₗ[ℂ] Fibre D.M (along f x):=
  (dr C E x).trans (D.identify.toDR (along f x))

theorem agrees {H:Flag P}{J:Flag Q}(h:BoundaryMaps.Agrees C H J)(x:Point X):
    (fibers E J x).map (across C D E x).toLinearMap=fibers D H (along f x):=by
  apply Submodule.comap_injective_of_surjective (across C D E x).surjective
  rw [Submodule.comap_map_eq_of_injective (across C D E x).injective]
  ext v
  change (E.identify.toDR x).symm v∈J x ↔
    (D.identify.toDR (along f x)).symm ((D.identify.toDR (along f x)) (dr C E x v))∈H (along f x)
  rw [LinearEquiv.symm_apply_apply,h];rfl

variable {k:AlgebraicBundleInverse.Inverse f D.M ≅ E.M}
  (hk:AlgebraicBundleInverse.Agrees f C D E k)
  (U:Chart E.M)(V:Chart D.M)(h:U.U.val≤f.left ⁻¹ᵁ V.U.val)
include hk
theorem across_value (v:V.sections)(x:Point X)(hx:x∈Op.locus U.U):
    across C D E x (sectionValue (copied D E U V h k v) x)=sectionValue v (along f x):=by
  apply (D.identify.toDR (along f x)).symm.injective
  rw [across,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  exact TransverseSpecialization.agreement f _ _ h C D E hk v x hx

variable (b:Module.Basis (Fin V.r) U.ring U.sections)(hb:∀i,b i=copied D E U V h k (V.frame i))
include hb
theorem represented (x:Point X)(hx:x∈Op.locus U.U)(v:Fin V.r→U.ring):
    across C D E x (sectionValue (b.equivFun.symm v) x)=
      (frame V (along f x) (h hx)).equivFun.symm (Op.char U.U hx ∘ v):=by
  have hm:origin x∈U.U.val:=hx
  rw [Module.Basis.equivFun_symm_apply,Module.Basis.equivFun_symm_apply,←MixedStalks.germ E.M x hm]
  simp only [map_sum,MixedStalks.germ E.M x hm,MixedStalks.multiple (M:=E.M) x hm,map_smul,comp_apply]
  apply Finset.sum_congr rfl
  intro j _
  refine congrArg₂ (· • ·) (scalar hx _) ?_
  rw [hb,across_value C D E hk U V h _ x hx]
  exact HodgeFlags.frame_eq V le_rfl (h hx) j

theorem generates {H:Flag P}{J:Flag Q}(he:BoundaryMaps.Agrees C H J)
    (A:Part E.M)(hg:Realizes E J A)(r:AlgebraicBundle.Frame.Basis A.N U.U.val) :
    Generates f V (fibers D H) U.U (fun i=>b.equivFun (HodgeFlags.sections U A r i)):=by
  intro x hx _ hy h'
  subst_vars
  let B:=HodgeFlags.algebraicFrame U A r
  let L:=(across C D E x).toLinearMap
  have eqn: vector V U.U (fun i=>b.equivFun (HodgeFlags.sections U A r i)) x hx _ hy=L ∘ B.b x hx:=by
    funext j
    have ht:=represented C D E hk U V h b hb x hx (b.equivFun (HodgeFlags.sections U A r j))
    rw [LinearEquiv.symm_apply_apply] at ht
    exact ht.symm
  rw [eqn]
  refine ⟨(B.independent x hx).map' L (LinearMap.ker_eq_bot.mpr (across C D E x).injective),?_⟩
  rw [HodgeFlags.span,Set.range_comp,←Submodule.map_span]
  change (HodgeFlags.span (B.b x hx)).map L=_
  rw [B.spans,(HodgeFlags.equals E J A).mp hg]
  exact agrees C D E he x

end d36across

/-!
## Algebraic descent of a proposed Betti step at every point in a smooth image
-/

section d36step

open AlgebraicGeometry AlgebraicBundle HodgeComparison HodgeBundles GeometricPeriods
open scoped AffineRings Classical Schemes AlgebraicGeometry
open Schemes (Point origin along)
open MixedInverseImage (base dr copied)
open HodgeWeights (Flag Realizes fibers)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{f:X⟶Y}{P:Pair Y}{Q:Pair X}
  (C:GeometricComparison.Compatible P Q f){d s:ℤ}
  (D:PerversePeriods.Realization P d)(E:PerversePeriods.Realization Q s)
variable {H:Flag P}{J:Flag Q}(h:BoundaryMaps.Agrees C H J)


open HodgeFlags (Step)
variable [Smooth f.left]
include h in
theorem step_at (ho:IsOpenMap f.left)(a:Step E.image J)(x:Point X):
    ∃T:MixedInverseImage.Tile (fibers D.image H),origin (along f x)∈T.open_:=by
  obtain ⟨k,⟨hk,_⟩,_⟩:=AlgebraicBundleInverse.geometric f C D.image E.image E.rational D.regular
  obtain ⟨A,hA⟩:=(HodgeFlags.criterion _ _).mp a
  obtain ⟨V,hV,_⟩:=shrink D.image.M ⊤ (origin (along f x)) trivial
  obtain ⟨U,g,hU,⟨r⟩,_⟩:=MixedComparison.local_split A (show origin x∈f.left ⁻¹ᵁ V.U.val from hV)
  obtain ⟨b,hb⟩:=MixedInverseImage.basis C D.image E.image hk E.rational D.regular U V g
  exact tile f _ _ _ _ g (generates C _ _ hk U V g b hb h A hA r) ho hU

theorem of_tiles (a:∀y:Point Y,∃T:MixedInverseImage.Tile (fibers D.image H),origin y∈T.open_):
    Step D.image H:=by
  have cover:(fibers D.image H).Covered:=by
    intro s
    obtain ⟨y,_,hy⟩:=MixedStalks.specializes s (show s∈⊤ from trivial)
    obtain ⟨T,hT⟩:=a y
    exact ⟨T,hy.mem_open T.open_.isOpen hT⟩
  exact (HodgeFlags.criterion D.image H).mpr ⟨_,HodgeWeights.space_eq D.image H cover⟩

include h in
theorem step (ho:IsOpenMap f.left)(hs:Function.Surjective (along f))(a:Step E.image J):Step D.image H:=by
  apply of_tiles
  intro y
  obtain ⟨x,rfl⟩:=hs y
  exact step_at C D E h ho a x

end d36step

end
end SharpPeriods.BoundaryDescent
