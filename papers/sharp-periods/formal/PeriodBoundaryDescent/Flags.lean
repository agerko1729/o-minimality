module

public import PeriodBoundaryDescent.Transverse

@[expose] public section

/-!
# Algebraic and horizontal steps and filtered variation
-/

namespace SharpPeriods.BoundaryDescent

open Set Function Filter Topology CategoryTheory

set_option autoImplicit false

noncomputable section

/-!
## Descent of flags agreeing pointwise on each fiber
-/

section d36agree

open AlgebraicGeometry AlgebraicBundle HodgeComparison HodgeBundles GeometricPeriods
open scoped AffineRings Classical Schemes AlgebraicGeometry
open Schemes (Point origin along)
open MixedInverseImage (base dr copied)
open HodgeWeights (Flag Realizes fibers)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{f:X⟶Y}{P:Pair Y}{Q:Pair X}
  (C:GeometricComparison.Compatible P Q f){d s:ℤ}
  (D:PerversePeriods.Realization P d)(E:PerversePeriods.Realization Q s)
variable {H:Flag P}{J:Flag Q}(h:BoundaryMaps.Agrees C H J)


def push (J:Flag Q)(x:Point X) := (J x).map (base C x).toLinearMap
def Constant (J:Flag Q):=∀(x y:Point X),along f x=along f y → HEq (push C J x) (push C J y)
variable (hs:Function.Surjective (along f))
def define (J:Flag Q):Flag P:=fun y=>cast
  (congrArg (fun z=>Submodule ℂ (MixedComparison.V P z)) (hs y).choose_spec) (push C J (hs y).choose)
theorem define_eq (c:Constant C J)(x:Point X):define C hs J (along f x)=push C J x:=by
  apply eq_of_heq
  refine HEq.trans ?_ (c _ _ (hs (along f x)).choose_spec)
  unfold define
  exact cast_heq _ _

theorem matched (c:Constant C J):BoundaryMaps.Agrees C (define C hs J) J :=by
  intro x
  rw [define_eq _ _ c,push,Submodule.comap_map_eq_of_injective (base C x).injective]

include h in
theorem push_eq (x:Point X):push C J x=H (along f x):=by
  rw [push,h,Submodule.map_comap_eq_of_surjective (base C x).surjective]
include h in
theorem constant:Constant C J:=by
  intro x y he
  rw [push_eq _ h,push_eq _ h,he]

include h hs in
theorem unique {H':Flag P}(he:BoundaryMaps.Agrees C H' J):H'=H:=by
  funext y
  obtain ⟨x,rfl⟩:=hs y
  exact (push_eq C he x).symm.trans (push_eq C h x)

include hs in
theorem exists_iff (J:Flag Q): (∃!H,BoundaryMaps.Agrees C H J) ↔ Constant C J:=by
  constructor
  · rintro ⟨H,h,_⟩
    exact constant C h
  intro c
  exact ⟨define C hs J,matched C hs c,fun _ he=>unique C (matched C hs c) hs he⟩

include h hs in
theorem increases {H':Flag P}{J':Flag Q}(h':BoundaryMaps.Agrees C H' J')(h₁:J≤J'):H≤H':=by
  intro y
  obtain ⟨x,rfl⟩:=hs y
  rw [←push_eq C h,←push_eq C h']
  exact Submodule.map_mono (h₁ x)

include h hs in
theorem rational (hc:MixedInverseImage.Rational C)(a:HodgeWeights.Rational J):HodgeWeights.Rational H:=by
  intro y
  obtain ⟨x,rfl⟩:=hs y
  apply MixedInverseImage.rational_weight (base C x).symm _ _ (a x)
  · intro v
    exact ((hc x ((base C x).symm v)).symm.trans (by rw [LinearEquiv.apply_symm_apply]))
  intro v
  exact (mem C h x ((base C x).symm v)).trans (by rw [LinearEquiv.apply_symm_apply];rfl)

end d36agree

/-!
## Algebraic and horizontal steps and filtered variation
-/

section d36flags

open AlgebraicGeometry AlgebraicBundle HodgeComparison HodgeBundles GeometricPeriods
open scoped AffineRings Classical Schemes AlgebraicGeometry
open Schemes (Point origin along)
open MixedInverseImage (base dr copied)
open HodgeWeights (Flag Realizes fibers)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{f:X⟶Y}{P:Pair Y}{Q:Pair X}
  (C:GeometricComparison.Compatible P Q f){d s:ℤ}
  (D:PerversePeriods.Realization P d)(E:PerversePeriods.Realization Q s)
variable {H:Flag P}{J:Flag Q}(h:BoundaryMaps.Agrees C H J)


open HodgeWeights (Rational RationalFlat)
open HodgeFlags (Step)
variable [Smooth f.left](ho:IsOpenMap f.left)(hs:Function.Surjective (along f))
include D E ho hs h in
theorem horizontal (hc:MixedInverseImage.Rational C)(a:Rational J)
    (p:Hodge.Parallel Q.germs (fun x v=>v∈J x)) :
    Rational H ∧ Hodge.Parallel P.germs (fun x v=>v∈H x):=by
  obtain ⟨A',ha',_⟩:=(HodgeWeights.correspondence E J a).mp p
  have s':Step E.image J:= (HodgeFlags.criterion E.image J).mpr ⟨A',ha'⟩
  obtain ⟨A,ha⟩:=(HodgeFlags.criterion D.image H).mp (step C D E h ho hs s')
  have hh':=HodgeWeights.stable _ J ha' ⟨fun x=>(RationalHodge.rational_iff _ _).mpr (a x),p⟩
  have hh:=lowers C D E h h ha ha ha' ha' hh' hs
  have e:=rational C h hs hc a
  exact ⟨e,(HodgeWeights.correspondence D H e).mpr ⟨A,ha,FilteredAction.preserves D.L A hh⟩⟩

include ho hs in
theorem variation {G:ℤ→Flag P}{V:ℤ→Flag Q}(g:∀i,BoundaryMaps.Agrees C (G i) (V i))
    (v:HodgeFlags.Variation E V):HodgeFlags.Variation D G:=by
  have a(i:ℤ):G (i+1)≤G i:=increases C (g _) hs (g i) (v.decreasing i)
  have b(i:ℤ):Step D.image (G i):=step C D E (g _) ho hs (v.step i)
  refine ⟨a,b,fun i=>?_⟩
  obtain ⟨A,ha⟩:=(HodgeFlags.criterion _ _).mp (b (i+1))
  obtain ⟨B,hb⟩:=(HodgeFlags.criterion _ _).mp (b i)
  obtain ⟨A',ha'⟩:=(HodgeFlags.criterion _ _).mp (v.step (i+1))
  obtain ⟨B',hb'⟩:=(HodgeFlags.criterion _ _).mp (v.step i)
  have ht:=(HodgeFlags.griffiths _ _ _ _ _ ha' hb' (v.decreasing i)).mp (v.transverse i)
  exact (HodgeFlags.griffiths _ _ _ _ _ ha hb (a i)).mpr (lowers C D E (g _) (g _) ha hb ha' hb' ht hs)

include ho hs in
theorem conditions {l:ℕ}{W:Fin (l+1)→Flag P}{G:ℤ→Flag P}
    {U:Fin (l+1)→Flag Q}{V:ℤ→Flag Q}(hc:MixedInverseImage.Rational C)
    (w:∀i,BoundaryMaps.Agrees C (W i) (U i))(g:∀p,BoundaryMaps.Agrees C (G p) (V p))
    (a:∀i,Rational (U i))(v:MixedFlags.Conditions U V E):MixedFlags.Conditions W G D:=
  ⟨fun i=>increases C (w _) hs (w _) (v.rising i),
    fun i=>(horizontal C D E (w i) ho hs hc (a i) (v.parallel i)).2,
    variation C D E ho hs g v.filtered⟩

end d36flags

end
end SharpPeriods.BoundaryDescent
