module

public import PeriodBoundaryDescent.Steps

@[expose] public section

/-!
# Griffiths transversality in the descended algebraic realization
-/

namespace SharpPeriods.BoundaryDescent

open Set Function Filter Topology CategoryTheory

set_option autoImplicit false

noncomputable section

/-!
## Lifting vector fields through a smooth morphism
-/

section d36smooth

open scoped Classical
open SharpPeriods.Lattice
variable (K L : Type) [CommRing K] [CommRing L] [Algebra K L]

theorem lift_derivative [Algebra.FormallySmooth K L] (D : RingDerivative K) :
    ∃ E : RingDerivative L, ∀ a, E.op (algebraMap K L a) = algebraMap K L (D.op a) := by
  let T := TrivSqZeroExt L L
  let : Algebra K T := (Proper.jet (algebraMap K L) D).toAlgebra
  let f : T →ₐ[K] L := { (TrivSqZeroExt.fstHom ℤ L L).toRingHom with commutes' := fun _ => rfl }
  have hf : Function.Surjective f := fun a => ⟨(a,0),rfl⟩
  have hz : IsNilpotent (RingHom.ker f) := by
    refine ⟨2,?_⟩
    rw [Submodule.pow_succ,Submodule.pow_one]
    refine le_bot_iff.mp (Ideal.mul_le.mpr (fun x hx y hy => ?_))
    change x.fst = 0 at hx
    change y.fst = 0 at hy
    change x*y = 0
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_mul,hx,zero_mul]; rfl
    · rw [TrivSqZeroExt.snd_mul,hx,hy]; simp
  let g := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id K L) f hf hz
  have hv (x : L) : (g x).fst = x := Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id K L) f hf hz x
  let E : RingDerivative L :=
    { op := (TrivSqZeroExt.sndHom L L).toAddMonoidHom.comp g.toRingHom.toAddMonoidHom
      product a b := by
        change (g (a*b)).snd = (g a).snd * b + a * (g b).snd
        rw [map_mul,TrivSqZeroExt.snd_mul,hv,hv,add_comm]
        rfl }
  exact ⟨E,fun a => congrArg TrivSqZeroExt.snd (g.commutes a)⟩


variable {A R:Type}[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]

theorem related (f:A→ₐ[ℂ]R) (h:f.toRingHom.Smooth)(d:Derivation ℂ A A):
    ∃g:Derivation ℂ R R,FormalConnection.Related f d g :=by
  let _:=f.toRingHom.toAlgebra
  have : Algebra.Smooth A R := RingHom.smooth_algebraMap.mp h
  let b:RingDerivative A:=⟨d.toLinearMap.toAddMonoidHom,fun a b=>by
    change d (a*b)=d a*b + a*d b
    rw [d.leibniz,smul_eq_mul,smul_eq_mul,mul_comm b,add_comm]⟩
  obtain ⟨e,he⟩:=lift_derivative A R b
  have eqn (v:A): e.op (f v)=f (d v):=he v
  have zero (t:ℂ):e.op (algebraMap ℂ R t)=0:=by rw [←f.commutes,eqn,d.map_algebraMap,map_zero]
  let v:R→ₗ[ℂ]R:={e.op with
    map_smul' t a:=by
      change e.op (t • a)=t • e.op a
      rw [Algebra.smul_def,Algebra.smul_def,e.product,zero,zero_mul,zero_add]}
  let g:Derivation ℂ R R:={v with
    map_one_eq_zero':=e.one
    leibniz' a b:=by
      change e.op (a*b)=a*e.op b+b*e.op a
      rw [e.product,mul_comm b,add_comm]}
  exact ⟨g,eqn⟩

end d36smooth

/-!
## The horizontal comparison commutes with related vector fields
-/

section d36formula

open AlgebraicGeometry AlgebraicBundle HodgeComparison HodgeBundles GeometricPeriods
open scoped AffineRings Classical Schemes AlgebraicGeometry
open Schemes (Point origin along)
open MixedInverseImage (base dr copied)
open HodgeWeights (Flag Realizes fibers)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{f:X⟶Y}{P:Pair Y}{Q:Pair X}
  (C:GeometricComparison.Compatible P Q f)(D:Image P)(E:Image Q)

variable {k:AlgebraicBundleInverse.Inverse f D.M ≅ E.M}
  (hp:AlgebraicBundleInverse.Parallel f E.F D.F k)
  (U:Chart E.M)(V:Chart D.M)(h:U.U.val≤f.left ⁻¹ᵁ V.U.val)
  (a:Derivation ℂ V.ring V.ring)(b:Derivation ℂ U.ring U.ring)
open TransverseSpecialization (ring)
theorem expansion (v:V.sections) :
    (D.F.affine V.U).apply a v=∑j,a (V.t j) • (D.F.affine V.U).apply (V.d j) v:=by
  have eqn:a=∑j,a (V.t j) • V.d j:=by
    apply V.coordinates.separates
    intro j
    simp [V.coordinates.dual]
  conv_lhs=>rw [eqn]
  simp

include hp in
theorem formula (e:FormalConnection.Related (ring f U.U V.U h) a b)(v:V.sections) :
    (E.F.affine U.U).apply b (copied D E U V h k v)=copied D E U V h k ((D.F.affine V.U).apply a v):=by
  refine (hp U V _ h (TransverseSpecialization.factors f U V h) b v).trans ?_
  rw [expansion D V a v,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [MixedInverseImage.scalar,e]
  rfl

end d36formula

/-!
## Griffiths transversality in the descended algebraic realization
-/

section d36down

open AlgebraicGeometry AlgebraicBundle HodgeComparison HodgeBundles GeometricPeriods
open scoped AffineRings Classical Schemes AlgebraicGeometry
open Schemes (Point origin along)
open MixedInverseImage (base dr copied)
open HodgeWeights (Flag Realizes fibers)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{f:X⟶Y}{P:Pair Y}{Q:Pair X}
  (C:GeometricComparison.Compatible P Q f){d s:ℤ}
  (D:PerversePeriods.Realization P d)(E:PerversePeriods.Realization Q s)
variable {H:Flag P}{J:Flag Q}(h:BoundaryMaps.Agrees C H J)


variable [Smooth f.left]
omit [Smooth f.left] in
include h in
theorem mem (x:Point X)(v:MixedComparison.V Q x) : v∈J x ↔ base C x v∈H (along f x):=by rw [h];rfl

variable {H' :Flag P}{J':Flag Q}(h':BoundaryMaps.Agrees C H' J')
  {A B:Part D.image.M}{A' B':Part E.image.M}
  (ha:Realizes D.image H A)(hb:Realizes D.image H' B)
  (ha':Realizes E.image J A')(hb':Realizes E.image J' B')
  (he:A'.Lowers B' E.image.F)
include h h' ha hb ha' hb' he

theorem lowers_at (x:Point X)(W:Op Y)(hx:along f x∈Op.locus W)
    (δ:Derivation ℂ (Op.ring W) (Op.ring W))(v:Op.sections W D.image.M)(hv:v∈A.sections W):
    D.image.identify.sectionClass ((D.image.F.affine W).apply δ v) (along f x)∈B.space D.image.identify (along f x):=by
  obtain ⟨k,⟨hk,hp⟩,_⟩:=AlgebraicBundleInverse.geometric f C D.image E.image E.rational D.regular
  obtain ⟨V,hV,j⟩:=shrink D.image.M W.val (origin (along f x)) hx
  obtain ⟨U,hU,g⟩:=shrink E.image.M (f.left ⁻¹ᵁ V.U.val) (origin x) hV
  let a:=Op.prolong W V.U j δ
  let u:=Stalk.cut D.image.M j v
  let e:=copied D.image E.image U V g k
  have hd (w:V.sections)(y:Point X)(hy:y∈Op.locus U.U):
      base C y (E.image.identify.sectionClass (e w) y)=D.image.identify.sectionClass w (along f y):=
    TransverseSpecialization.agreement f _ _ g C _ _ hk _ _ hy
  have hh:e u∈A'.sections U.U:=by
    refine (MixedComparison.flag_iff E.image _ _).mpr fun y hy=>?_
    rw [ha',mem C h,hd _ y hy,←ha]
    exact (MixedComparison.flag_iff D.image _ _).mp (MixedStrictness.cuts D.image W A j hv) _ (g hy)
  obtain ⟨b,hh'⟩:=related _ (smooth f _ _ g) a
  have ht: (E.image.F.affine U.U).apply b (e u)∈B'.sections U.U:=by
    obtain ⟨v',e'⟩:=hh
    rw [←e']
    exact he U.U b v'
  have hr: (E.image.F.affine U.U).apply b (e u)=e ((D.image.F.affine V.U).apply a u):=
    formula D.image E.image hp U V g a b hh' u
  have heq: D.image.identify.sectionClass ((D.image.F.affine V.U).apply a u) (along f x)=
      D.image.identify.sectionClass ((D.image.F.affine W).apply δ v) (along f x):=by
    rw [show (D.image.F.affine V.U).apply a u=Stalk.cut D.image.M j _ from (D.image.F.res j (Op.related W V.U j δ) v).symm]
    exact MixedStrictness.cut _ _ _ hx j hV _
  have e':=(MixedComparison.flag_iff E.image B' _).mp ht x hU
  rw [hr,hb',mem C h',hd _ x hU,heq,←hb] at e'
  exact e'

theorem lowers (hs:Function.Surjective (along f)) : A.Lowers B D.image.F:=by
  intro W δ v
  refine (MixedComparison.flag_iff D.image _ _).mpr fun y hy=>?_
  obtain ⟨x,rfl⟩:=hs y
  exact lowers_at C D E h h' ha hb ha' hb' he x W hy δ _ ⟨v,rfl⟩

end d36down

end
end SharpPeriods.BoundaryDescent
