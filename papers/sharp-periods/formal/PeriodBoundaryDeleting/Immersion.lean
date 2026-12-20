module

public import PeriodBoundarySupport.Theorem

@[expose] public section

/-!
# Unchanged fibers on the complement of the original marking
-/

namespace SharpPeriods.BoundaryDeleting

open Set Function Filter Topology CategoryTheory AlgebraicGeometry

set_option autoImplicit false

noncomputable section

/-!
## Closed injections of pullbacks and composition of changes of base
-/

section d59pull

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (affine Point along pr₁ pr₂ pullMap join join_fst join_snd)
open BoundaryAffine (bijective relative)
variable {X Y W V S:Schemes.Space}(f:X⟶Y)(p:Y⟶W)(q:X⟶V)(c:V⟶W)(g:S⟶V)

theorem square (x:X⟶W)(u:S⟶W):IsPullback (pr₁ x u).left (pr₂ x u).left x.left u.left:=
  IsPullback.of_hasPullback _ _
theorem sq (x:X⟶W)(u:S⟶W):pr₁ x u≫x=pr₂ x u≫u:=Over.OverMorphism.ext (square x u).w

variable (h:IsPullback f.left q.left p.left c.left)
include h in
theorem outer:IsPullback (Over.Hom.left (pr₁ q g≫f)) (pr₂ q g).left p.left (Over.Hom.left (g≫c)):=
  (square q g).paste_horiz h

def through:=join p (g≫c) (pr₁ q g≫f) (pr₂ q g) (Over.OverMorphism.ext (outer f p q c g h).w)
instance :IsIso (through f p q c g h).left:=by
  let a:=outer f p q c g h
  have e:(through f p q c g h).left=a.isoPullback.hom:=by
    apply Limits.pullback.hom_ext
    · exact (Limits.pullback.lift_fst ..).trans a.isoPullback_hom_fst.symm
    exact (Limits.pullback.lift_snd ..).trans a.isoPullback_hom_snd.symm
  rw [e]
  infer_instance
theorem through_left:through f p q c g h≫pr₁ p (g≫c)=pr₁ q g≫f:=join_fst ..
theorem through_right:through f p q c g h≫pr₂ p (g≫c)=pr₂ q g:=join_snd ..

variable (u:S⟶W)(v:X⟶W)(e:f≫p=v)
def enter:=join p u (pr₁ v u≫f) (pr₂ v u) (by rw [Category.assoc,e,sq])
theorem enter_left:enter f p u v e≫pr₁ p u=pr₁ v u≫f:=join_fst ..
theorem enter_right:enter f p u v e≫pr₂ p u=pr₂ v u:=join_snd ..

theorem inner:IsPullback (pr₁ v u).left (enter f p u v e).left f.left (pr₁ p u).left:=by
  have a:IsPullback (pr₁ v u).left ((enter f p u v e).left ≫ (pr₂ p u).left) (f.left≫p.left) u.left:=by
    change IsPullback _ (Over.Hom.left (enter f p u v e≫pr₂ p u)) (Over.Hom.left (f≫p)) _
    rw [e,enter_right]
    exact square _ _
  exact a.of_bot (congrArg Over.Hom.left (enter_left _ _ _ _ _).symm) (square _ _)

instance [IsClosedImmersion f.left]:IsClosedImmersion (enter f p u v e).left:=
  MorphismProperty.of_isPullback (P:=@IsClosedImmersion) (inner _ _ _ _ _) inferInstance

theorem entering (x:Point (Schemes.pull p u))(ht:along (pr₁ p u) x∈range (along f)):
    x∈range (along (enter f p u v e)):=by
  obtain ⟨y,hy⟩:=ht
  have hp:y≫v=(x≫pr₂ p u)≫u:=by
    change y≫f=x≫pr₁ p u at hy
    rw [←e,←Category.assoc,hy,Category.assoc,sq,Category.assoc]
  let z:=join v u y (x≫pr₂ p u) hp
  refine ⟨z,Schemes.pull_ext p u ?_ ?_⟩
  · change (z≫enter _ _ _ _ _)≫_=_
    rw [Category.assoc,enter_left,←Category.assoc,show z≫pr₁ v u=y from join_fst ..]
    exact hy
  change (z≫enter _ _ _ _ _)≫_=_
  rw [Category.assoc,enter_right]
  exact join_snd ..

end d59pull

/-!
## The deleted locus is contained in the marking
-/

section d59primes

open scoped Classical Schemes AffineRings AlgebraicGeometry RelativeBetti.Geometric
open Schemes (affine Point along pr₁ pr₂ pullMap join join_fst join_snd)
open BoundaryAffine (bijective relative)
open Schemes (specMap cut)
open BoundaryAffine (T inc project under map right p j)
open BoundarySupport (mark support ideal retained)
open DeligneExcision (UniqueAway)
open MarkedScheme (Pt atPt)
variable {A R C:Type}[CommRing A][CommRing R][CommRing C][Algebra ℂ A][Algebra ℂ R][Algebra ℂ C]
  [Algebra A R][Algebra A C][IsScalarTower ℂ A R][IsScalarTower ℂ A C]
theorem inverse (g:R→ₐ[ℂ]C)(I:Ideal R)(x:Pt C):
    x∈range (along (cut (I.map g.toRingHom))) ↔ along (specMap g) x∈ range (along (cut I)):=by
  obtain ⟨w,rfl⟩:=(Schemes.affineHomeo _).surjective x
  change specMap _∈DeligneModification.mark _ ↔ specMap w≫specMap g ∈ DeligneModification.mark _
  rw [←Schemes.spec_comp,DeligneNormalization.cut_iff,DeligneNormalization.cut_iff]
  exact Ideal.map_le_iff_le_comap

theorem outside (I:Ideal R){x:Pt R}(hx:x∉range (along (cut I))):x∈range (along (cut (ideal I))):=by
  obtain ⟨w,rfl⟩:=(Schemes.affineHomeo _).surjective x
  have : (RingHom.ker w.toRingHom).IsPrime:=RingHom.ker_isPrime w.toRingHom
  exact (DeligneNormalization.cut_iff ..).mpr (BoundarySupport.includes (mt (DeligneNormalization.cut_iff ..).mpr hx))

end d59primes

/-!
## A closed immersion on the original base change of the pair
-/

section d59map

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (affine Point along pr₁ pr₂ pullMap join join_fst join_snd)
open BoundaryAffine (bijective relative)
open Schemes (specMap cut)
open BoundaryAffine (T inc project under map right p j)
open BoundarySupport (mark support ideal retained)
open DeligneExcision (UniqueAway)
open MarkedScheme (Pt atPt)
variable {A R C:Type}[CommRing A][CommRing R][CommRing C][Algebra ℂ A][Algebra ℂ R][Algebra ℂ C]
  [Algebra A R][Algebra A C][IsScalarTower ℂ A R][IsScalarTower ℂ A C]
variable {S:Schemes.Space}(g:S⟶affine C)(I:Ideal R)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
local notation "Z" => T A R C
local notation "V" => mark A R C I
local notation "W" => support V
local notation "J" => retained Z V
local notation "h" => cut (ideal V)
local notation "G" => g≫map A C
omit [Algebra ℂ R][IsScalarTower ℂ A R] in
theorem commutes:h≫under A R C=map C W:=by
  change specMap (Ideal.Quotient.mkₐ ℂ (ideal V))≫specMap (inc C Z)=specMap (inc C W)
  rw [←Schemes.spec_comp]
  exact congrArg specMap (AlgHom.ext (Ideal.Quotient.mk_algebraMap C _))

abbrev up:=enter h (map C Z) g (map C W) (commutes (A:=A) (C:=C) I)
abbrev down:=through (project A R C) (map A R) (under A R C) (map A C) g (BoundaryAffine.square ..)
def arrow:Schemes.pull (map C W) g ⟶ Schemes.pull (map A R) G:=up (A:=A) g I≫down (A:=A) (R:=R) g
local notation "r" => arrow (A:=A) g I
instance :IsClosedImmersion (r).left:=by
  change IsClosedImmersion ((up (A:=A) g I).left≫(down (A:=A) (R:=R) g).left)
  infer_instance

theorem base:r≫p R G=p W g:=by
  unfold arrow up down p
  rw [Category.assoc,through_right,enter_right]
theorem projects:r≫pr₁ (map A R) G=pr₁ (map C W) g≫h≫project A R C:=by
  unfold arrow up down
  rw [Category.assoc,through_left,←Category.assoc,enter_left,Category.assoc]

theorem full:range (along (j W g J))=along r ⁻¹' range (along (j R G I)):=by
  ext a
  change a∈range (along (pullMap _ _ _)) ↔ along r a∈range (along (pullMap _ _ _))
  rw [relative,relative]
  have d:=congrArg (fun t=>along t a) (projects (A:=A) g I)
  rw [Schemes.along_comp r _,Schemes.along_comp (pr₁ (map C W) g) _, Schemes.along_comp h _,comp_apply,comp_apply,comp_apply] at d
  rw [d]
  exact (inverse (Ideal.Quotient.mkₐ ℂ (ideal V)) V _).trans (inverse (right A R C) I _)

end d59map

/-!
## Unchanged fibers on the complement of the original marking
-/

section d59unique

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (affine Point along pr₁ pr₂ pullMap join join_fst join_snd)
open BoundaryAffine (bijective relative)
open Schemes (specMap cut)
open BoundaryAffine (T inc project under map right p j)
open BoundarySupport (mark support ideal retained)
open DeligneExcision (UniqueAway)
open MarkedScheme (Pt atPt)
variable {A R C:Type}[CommRing A][CommRing R][CommRing C][Algebra ℂ A][Algebra ℂ R][Algebra ℂ C]
  [Algebra A R][Algebra A C][IsScalarTower ℂ A R][IsScalarTower ℂ A C]
variable {S:Schemes.Space}(g:S⟶affine C)(I:Ideal R)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
local notation "Z" => T A R C
local notation "V" => mark A R C I
local notation "W" => support V
local notation "J" => retained Z V
local notation "h" => cut (ideal V)
local notation "G" => g≫map A C
local notation "r" => arrow (A:=A) g I
local notation "a" => up (A:=A) g I
local notation "b" => down (A:=A) (R:=R) g
theorem unique:UniqueAway (DeligneModification.map r) (range (along (j R G I))):=by
  intro y hy
  obtain ⟨t,rfl⟩:=(bijective b).surjective y
  have hy':along (pr₁ (map A R) G) (along b t)∉range (along (cut I)):=
    mt (relative _ _ _ _).mpr hy
  have hj:along (pr₁ (map C Z) g) t∉range (along (cut V)):=by
    intro hv
    have hz:=(inverse (right A R C) I _).mp hv
    apply hy'
    have eqn:=congrArg (fun s=>along s t) (through_left _ _ _ _ g (BoundaryAffine.square A R C))
    change along (b≫pr₁ (map A R) G) t=along (pr₁ (map C Z) g≫project A R C) t at eqn
    rw [Schemes.along_comp,Schemes.along_comp,comp_apply,comp_apply] at eqn
    rw [eqn]
    exact hz
  obtain ⟨z,hz⟩:=(entering h _ g _ (commutes (A:=A) (C:=C) I) t (outside V hj))
  have he:along r z=along b t:=by
    change along (a≫b) z=_
    rw [Schemes.along_comp,comp_apply,show along a z=t from hz]
  exact ⟨z,he,fun x ex=>Schemes.along_inj r (ex.trans he.symm)⟩

end d59unique

end
end SharpPeriods.BoundaryDeleting
