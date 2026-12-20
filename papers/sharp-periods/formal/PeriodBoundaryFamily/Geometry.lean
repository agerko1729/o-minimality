module

public import PeriodBoundaryFamily.Specialization

@[expose] public section

/-!
# The special-fiber presentation commutes with the normalization
-/

namespace SharpPeriods.BoundaryFamily

open Set Function Filter Topology CategoryTheory AlgebraicGeometry DeligneKummer

set_option autoImplicit false

noncomputable section

/-!
## The affine base-change square on schemes
-/

section d34pb

open scoped Classical
variable {B:Type}[CommRing B]{n m:ℕ}{P:Poles B n}(M:Marks P m)
  {ι:Type}(p:Fin (m+1)→ι)

open scoped Schemes AlgebraicGeometry AffineRings
open Schemes (affine specMap along Character)
open MarkedScheme (Pt atPt base coord model)
variable [Algebra ℂ B]
open DeligneLineBase (move poles marks)
variable (x:Character B)

section
variable {D E:Type}[CommRing D][CommRing E][Algebra B D][Algebra ℂ D]
  [IsScalarTower ℂ B D][Algebra ℂ E](g:D→ₐ[ℂ]E)
  (hw:∀a:B,g (algebraMap B D a)=algebraMap ℂ E (x a))(hg:Surjective g)
  (hk:RingHom.ker g=K x D)
include hw hg hk
theorem pullback : IsPullback (specMap g).left (affine E).hom
    (specMap (IsScalarTower.toAlgHom ℂ B D)).left (specMap x).left:=by
  apply isPullback_SpecMap_of_isPushout
  apply IsPushout.mk'
  · apply CommRingCat.hom_ext
    exact RingHom.ext hw
  · intro T v w e _
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    obtain ⟨b,rfl⟩:=hg a
    exact congrArg (fun c:CommRingCat.of D⟶T=>c.hom b) e
  intro T a b e
  have h (y:B):a.hom (algebraMap B D y)=b.hom (x y):=
    congrArg (fun c:CommRingCat.of B⟶T=>c.hom y) e
  have H:RingHom.ker g.toRingHom≤RingHom.ker a.hom:=by
    change RingHom.ker g ≤ _
    rw [hk]
    apply Ideal.map_le_iff_le_comap.mpr
    intro y hy
    change a.hom (algebraMap B D y)=0
    rw [h,show x y=0 from hy,map_zero]
  let l:=g.toRingHom.liftOfSurjective hg ⟨a.hom,H⟩
  have he:l.comp g.toRingHom=a.hom:=RingHom.liftOfSurjective_comp _ _ _
  refine ⟨CommRingCat.ofHom l,CommRingCat.hom_ext he,?_⟩
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change l (algebraMap ℂ E c)=b.hom c
  have h' : x (algebraMap ℂ B c)=c:=x.commutes c
  rw [←h',←hw,←h]
  exact DFunLike.congr_fun he _
end

theorem square : IsPullback (specMap (reduce M p x)).left (affine (Fiber M p x)).hom
    (projection M p).left (specMap x).left :=
  pullback x _ (reduce_c M p x) (reduce_surj M p x) (kernel M p x)

def fiberIso : affine (Fiber M p x) ≅ Schemes.fiber (projection M p) (specMap x) :=
  Over.isoMk (square M p x).isoPullback (square M p x).isoPullback_hom_snd

theorem iso_over : (fiberIso M p x).hom≫Schemes.inclusion (projection M p) (specMap x)=
    specMap (reduce M p x) := Over.OverMorphism.ext (square M p x).isoPullback_hom_fst

end d34pb

/-!
## The special-fiber presentation commutes with the normalization
-/

section d34pt

open scoped Classical
variable {B:Type}[CommRing B]{n m:ℕ}{P:Poles B n}(M:Marks P m)
  {ι:Type}(p:Fin (m+1)→ι)

open scoped Schemes AlgebraicGeometry AffineRings
open Schemes (affine specMap along Character)
open MarkedScheme (Pt atPt base coord model)
variable [Algebra ℂ B]
open DeligneLineBase (move poles marks)
open DeligneLineBetti (atPoint)
variable (s:Set ι)(x:Pt B)

abbrev R:=(Fiber M p (atPt x))
abbrev normalized:=DelignePinchedCurves.pinched (MarkedScheme.fiber M x) p
abbrev incl:=specMap (reduce M p (atPt x))
abbrev space:=(RelativeBetti.family (projection M p) (relative M p s)).bundle.space x
def send (v:Pt (R M p x)) : space M p s x :=
  ⟨along (incl M p x) v,by
    apply (Schemes.affineHomeo _).symm.injective
    apply AlgHom.ext
    intro b
    change atPt (along (projection M p) (along (incl M p x) v)) b=atPt x b
    rw [MarkedScheme.along,MarkedScheme.along,AlgHom.comp_apply,AlgHom.comp_apply]
    change atPt v (reduce M p (atPt x) (algebraMap B _ b))=_
    rw [reduce_c,AlgHom.commutes];rfl⟩

theorem lift_eq (z:(model M).bundle.space x) :
    (atPoint (poles P (atPt x)) z).comp (move P (atPt x))=
      atPt (MarkedScheme.lift M (MarkedScheme.insert M x z)):=by
  apply DeligneLineBase.ext
  · intro b
    rw [AlgHom.comp_apply,DeligneLineBase.move_c,AlgHom.commutes,←MarkedScheme.project,MarkedScheme.base_lift];rfl
  rw [AlgHom.comp_apply,DeligneLineBase.move_t]
  exact (DeligneLineBetti.at_t (poles P (atPt x)) z).trans (MarkedScheme.coord_lift M (MarkedScheme.insert M x z)).symm

theorem embedding : IsEmbedding (send M p s x) := by
  let _ : IsClosedImmersion (incl M p x).left:=IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (reduce M p (atPt x)).toRingHom) (reduce_surj M p _)
  exact (Schemes.closed_embedding (incl M p x)).isEmbedding.codRestrict _ (fun v=>(send M p s x v).property)

variable [Smooth (affine B).hom]
theorem send_f (z:(model M).bundle.space x) :
    send M p s x (specMap ((atPoint _ z).comp (normalized M p x).f))=(cover M p s).f x z:=by
  apply Subtype.ext
  change along (incl M p x) _=along (normalize M p) (MarkedScheme.lift M (MarkedScheme.insert M x z))
  rw [←show specMap (atPt (MarkedScheme.lift M (MarkedScheme.insert M x z)))=_ from (Schemes.affineHomeo _).apply_symm_apply _]
  rw [←lift_eq]
  change specMap _≫specMap _=specMap _≫specMap _
  rw [←Schemes.spec_comp,←Schemes.spec_comp]
  rfl

theorem send_onto : Surjective (send M p s x):=by
  intro y
  obtain ⟨z,rfl⟩:=(cover M p s).onto _ y
  exact ⟨_,send_f M p s x z⟩
def identify:=((embedding M p s x).toHomeomorphOfSurjective (send_onto M p s x)).symm

def actual : BoundaryCurves.AffineModel (cover M p s) x (R M p x) where
  I:=DelignePinchedCurves.ideal (MarkedScheme.fiber M x) (R M p x)
  f:=(normalized M p x).f
  normalizes:=(normalized M p x).birational
  covers:=(normalized M p x).covers
  support:=(normalized M p x).support
  h:=identify M p s x
  commutes z:=(identify M p s x).symm.injective (by
    rw [Homeomorph.symm_apply_apply];exact (send_f M p s x z).symm)

end d34pt

end
end SharpPeriods.BoundaryFamily
