module

public import PeriodBoundaryFamily.Theorem
public import PeriodBoundaryFinite.Theorem
public import PeriodBoundaryRational.Theorem

@[expose] public section

/-!
# The reduced affine fiber as the common geometry of all sheets
-/

namespace SharpPeriods.BoundaryAffine

open Set Function Filter Topology CategoryTheory AlgebraicGeometry

set_option autoImplicit false

noncomputable section

/-!
## Tensor product coordinates for a twice pulled-back affine family
-/

section d41change

open scoped Classical TensorProduct Schemes AlgebraicGeometry AffineRings RelativeBetti.Geometric
open Schemes (affine specMap along Point Character pr₁ pr₂ pullMap)
open DeligneKummer (Poles Marks)
open MarkedScheme (Pt atPt model base coord)
variable (A R B:Type)[CommRing A][CommRing R][CommRing B][Algebra ℂ A][Algebra ℂ R][Algebra ℂ B]
  [Algebra A R][Algebra A B][IsScalarTower ℂ A R][IsScalarTower ℂ A B]

abbrev T:=B⊗[A]R
abbrev inc:=IsScalarTower.toAlgHom ℂ A R
abbrev map:=specMap (inc A R)
abbrev right:R→ₐ[ℂ]T A R B:=Algebra.TensorProduct.includeRight.restrictScalars ℂ
abbrev project:=specMap (right A R B)
abbrev under:=map B (T A R B)

theorem square:IsPullback (project A R B).left (under A R B).left (map A R).left (map A B).left:=
  isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A B R).flip

variable {A B}{S:Schemes.Space}(g:S⟶affine A)(f:affine B⟶S)(e:f≫g=map A B)
abbrev p:=pr₂ (map A R) g
abbrev j (I:Ideal R):=pullMap (map A R) g (Schemes.cut I)

include e in
theorem commutes:project A R B≫map A R=(under A R B≫f)≫g:=by
  rw [Category.assoc,e]
  exact Over.OverMorphism.ext (square A R B).w

def first :=Schemes.join (map A R) g (project A R B) (under A R B≫f) (commutes R g f e)
theorem left:first R g f e≫pr₁ (map A R) g=project A R B:=by
  apply Over.OverMorphism.ext
  exact Limits.pullback.lift_fst ..
theorem across:first R g f e≫p R g=under A R B≫f:=by
  apply Over.OverMorphism.ext
  exact Limits.pullback.lift_snd ..

theorem inside:IsPullback (first R g f e).left (under A R B).left (p R g).left f.left:=by
  have h:=square A R B
  rw [←left R g f e,←e] at h
  exact h.of_right (congrArg Over.Hom.left (across R g f e)) (IsPullback.of_hasPullback _ _)

def second:=Schemes.join (p R g) f (first R g f e) (under A R B) (across R g f e)
instance : IsIso (second R g f e).left:=by
  have h: (second R g f e).left=(inside R g f e).isoPullback.hom:=by
    apply Limits.pullback.hom_ext
    · exact (Limits.pullback.lift_fst ..).trans ((inside R g f e).isoPullback_hom_fst.symm)
    exact (Limits.pullback.lift_snd ..).trans ((inside R g f e).isoPullback_hom_snd.symm)
  rw [h];infer_instance
theorem to_left: second R g f e ≫ pr₁ (p R g) f ≫ pr₁ (map A R) g=project A R B:=by
  have eqn: second R g f e≫pr₁ (p R g) f=first R g f e:=by
    apply Over.OverMorphism.ext
    exact Limits.pullback.lift_fst ..
  rw [←Category.assoc,eqn,left]
theorem to_right:second R g f e≫pr₂ (p R g) f=under A R B:=by
  apply Over.OverMorphism.ext
  exact Limits.pullback.lift_snd ..

end d41change

/-!
## The reduced affine fiber as the common geometry of all sheets
-/

section d41reduce

open scoped Classical TensorProduct Schemes AlgebraicGeometry AffineRings RelativeBetti.Geometric
open Schemes (affine specMap along Point Character pr₁ pr₂ pullMap)
open DeligneKummer (Poles Marks)
open MarkedScheme (Pt atPt model base coord)
variable (A R B:Type)[CommRing A][CommRing R][CommRing B][Algebra ℂ A][Algebra ℂ R][Algebra ℂ B]
  [Algebra A R][Algebra A B][IsScalarTower ℂ A R][IsScalarTower ℂ A B]

namespace Fiber
variable {A B}(u:Pt A)
abbrev E:= (Schemes.points (map A R) (𝟙 (affine R))).space u
def ideal : Ideal R:=⨅v:E R u,RingHom.ker (atPt v.val)
abbrev Q:=R ⧸ ideal R u
abbrev quot : R→ₐ[ℂ]Q R u:=Ideal.Quotient.mkₐ ℂ _
theorem project (v:E R u) (w:A) : atPt v.val (inc A R w)=atPt u w:=by
  have a:along (map A R) v.val=u:=v.prop
  exact DFunLike.congr_fun ((MarkedScheme.along _ _).symm.trans (congrArg atPt a)) w
theorem constant (w:A):quot R u (inc A R w)=algebraMap ℂ (Q R u) (atPt u w):=by
  rw [←(quot R u).commutes,←sub_eq_zero,←map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  refine Ideal.mem_iInf.mpr fun v=>?_
  change atPt v.val (_-_) = 0
  rw [map_sub,project,AlgHom.commutes]
  exact sub_self _
def send (z:Pt (Q R u)):E R u:=⟨along (specMap (quot R u)) z,by
  change along (map A R) _ = u
  apply (Schemes.affineHomeo A).symm.injective
  apply AlgHom.ext
  intro w
  change atPt (along (map A R) (along (specMap (quot R u)) z)) w=atPt u w
  rw [MarkedScheme.along,MarkedScheme.along,AlgHom.comp_apply,AlgHom.comp_apply,constant,AlgHom.commutes];rfl⟩

theorem onto:Surjective (send R u):=by
  intro v
  let a:=Ideal.Quotient.liftₐ (ideal R u) (atPt v.val) (fun b hb=>show atPt v.val b=0 from Ideal.mem_iInf.mp hb v)
  refine ⟨specMap a,Subtype.ext ?_⟩
  change specMap a≫specMap (quot R u)=v.val
  rw [←Schemes.spec_comp]
  exact (Schemes.affineHomeo R).apply_symm_apply v.val

def homeo : Pt (Q R u)≃ₜE R u:=by
  have :IsClosedImmersion (specMap (quot R u)).left:=DeligneNormalization.cut_closed _
  exact ((Schemes.closed_embedding _).isEmbedding.codRestrict _ (fun v=>(send R u v).prop)).toHomeomorphOfSurjective (onto R u)

end Fiber
variable {A B}{S:Schemes.Space}[Smooth S.hom](g:S⟶affine A)(I:Ideal R)(x:Point S)

def site : BoundaryRational.Site (p R g) (j R g I) x where
  R:=Fiber.Q R (along g x)
  h:=((Schemes.geometric (map A R) (Schemes.cut I) g).point x).trans (Fiber.homeo R (along g x)).symm

end d41reduce

end
end SharpPeriods.BoundaryAffine
