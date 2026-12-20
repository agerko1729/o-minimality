module

public import PeriodBoundaryAffine.Models

@[expose] public section

/-!
# From affine curve equations to admissible mixed relative cohomology
-/

namespace SharpPeriods.BoundaryAffine

open Set Function Filter Topology CategoryTheory AlgebraicGeometry

set_option autoImplicit false

noncomputable section

/-!
## Identification of the affine fiber ring up to reduction
-/

section d41rad

open scoped Classical TensorProduct Schemes AlgebraicGeometry AffineRings RelativeBetti.Geometric
open Schemes (affine specMap along Point Character pr₁ pr₂ pullMap)
open DeligneKummer (Poles Marks)
open MarkedScheme (Pt atPt model base coord)
variable (A R B:Type)[CommRing A][CommRing R][CommRing B][Algebra ℂ A][Algebra ℂ R][Algebra ℂ B]
  [Algebra A R][Algebra A B][IsScalarTower ℂ A R][IsScalarTower ℂ A B]

namespace Fiber
variable {A}(u:Pt A)[Algebra.FiniteType ℂ R]
theorem radical : ideal R u=((RingHom.ker (atPt u)).map (algebraMap A R)).radical:=by
  let J:Ideal R:=(RingHom.ker (atPt u)).map (algebraMap A R)
  have :IsJacobsonRing R:=isJacobsonRing_of_finiteType (A:=ℂ)
  refine le_antisymm ?_ (le_iInf fun v=>?_)
  · change ideal R u≤J.radical
    rw [Ideal.radical_eq_jacobson]
    refine le_sInf fun H ⟨ha,hb⟩=>?_
    let _:=hb
    obtain ⟨v,hv⟩:=AlgebraicBundleFree.complex_quotient H
    have e:v.comp (inc A R)=atPt u:=by
      ext a
      have hd:a-algebraMap ℂ A (atPt u a)∈RingHom.ker (atPt u):=by
        change atPt u (_-_)=0
        rw [map_sub,AlgHom.commutes]; exact sub_self _
      have hz:=ha (Ideal.mem_map_of_mem (algebraMap A R) hd)
      rw [←hv] at hz
      change v (inc A R (a-_))=0 at hz
      rw [map_sub,map_sub,AlgHom.commutes,AlgHom.commutes] at hz
      exact sub_eq_zero.mp hz
    let z:E R u:=⟨specMap v,by
      change specMap v≫specMap (inc A R)=u
      rw [←Schemes.spec_comp,e];exact (Schemes.affineHomeo A).apply_symm_apply _⟩
    rw [←hv,←show atPt z.val=v from (Schemes.affineHomeo R).symm_apply_apply v]
    exact iInf_le _ z
  apply le_trans _ (RingHom.ker_isPrime _).radical.le
  apply Ideal.radical_mono
  refine Ideal.map_le_iff_le_comap.mpr (fun a ha=>?_ )
  exact (project R u v a).trans ha
end Fiber

end d41rad

/-!
## The canonical mixed variation on the actual base change of the pair
-/

section d41ready

open scoped Classical TensorProduct Schemes AlgebraicGeometry AffineRings RelativeBetti.Geometric
open Schemes (affine specMap along Point Character pr₁ pr₂ pullMap)
open DeligneKummer (Poles Marks)
open MarkedScheme (Pt atPt model base coord)
variable (A R B:Type)[CommRing A][CommRing R][CommRing B][Algebra ℂ A][Algebra ℂ R][Algebra ℂ B]
  [Algebra A R][Algebra A B][IsScalarTower ℂ A R][IsScalarTower ℂ A B]
variable {A}{S:Schemes.Space}[Smooth S.hom][CompactSpace S.left][Algebra.FiniteType ℂ R]
  (g:S⟶affine A)(I:Ideal R)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
open GeometricPeriods
open BoundaryMixed (weights Both)
open AdmissibleGraded (level)
open MarkedWeights (centers)

abbrev Product:=(RelativeBetti.family (p R g) (j R g I)).Trivializes
def pair (a:Product R g I) : Pair S where
  X:=Schemes.pull (map A R) g
  Y:=Schemes.pull (Schemes.cut I≫map A R) g
  p:=p R g
  i:=j R g I
  degree:=1
  stable:=RelativeBetti.Local.of_product a
abbrev System (a:Product R g I):=MixedFlags.System (pair R g I a) 2 (TateVariation.weight MarkedVariation.a)

def Ready : Prop:=∃(a:Product R g I)(U:System R g I a),
    (∀d (D:PerversePeriods.Realization (pair R g I a) d),MixedFlags.Accepted U D ∧ Both U D) ∧
    ∀y,Nonempty (site R g I y).Data ∧ ∀(Z:(site R g I y).Data)(k:ℤ),
      level (weights U y) centers k=Z.W k ∧ U.G k y=Z.F k

variable {B R I}{n m:ℕ}{P:Poles B n}{M:Marks P m}{u:T A R B →ₐ[B]P.Ring}
  (f:affine B⟶S)(e:f≫g=map A B)[Smooth (affine B).hom][IsProper f.left]
  [AlgebraicGeometry.Etale f.left](hs:Function.Surjective f.left)(D:Data I M u)

include hs D e in
theorem ready:Ready R g I:=by
  let q:=D.cover g f e
  have h:=D.covered g f e
  have H:=BoundaryRational.result q hs h
  exact ⟨H.product,BoundaryRational.system q hs h,H.admissible,H.intrinsic⟩

end d41ready

/-!
## From affine curve equations to admissible mixed relative cohomology
-/

section d41summary

open scoped Classical TensorProduct Schemes AlgebraicGeometry AffineRings RelativeBetti.Geometric
open Schemes (affine specMap along Point Character pr₁ pr₂ pullMap)
open DeligneKummer (Poles Marks)
open MarkedScheme (Pt atPt model base coord)
variable (A R B:Type)[CommRing A][CommRing R][CommRing B][Algebra ℂ A][Algebra ℂ R][Algebra ℂ B]
  [Algebra A R][Algebra A B][IsScalarTower ℂ A R][IsScalarTower ℂ A B]
variable {A}{S:Schemes.Space}[Smooth S.hom][CompactSpace S.left][Algebra.FiniteType ℂ R]
  (g:S⟶affine A)(I:Ideal R)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
open GeometricPeriods
open BoundaryMixed (weights Both)
open AdmissibleGraded (level)
open MarkedWeights (centers)

structure Claims:Prop where
  fibers:∀ {A R:Type}[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R][Algebra A R][IsScalarTower ℂ A R]
    (x:Pt A)[Algebra.FiniteType ℂ R],Fiber.ideal R x=((RingHom.ker (atPt x)).map (algebraMap A R)).radical
  mixed:∀ {A R B:Type}[CommRing A][CommRing R][CommRing B][Algebra ℂ A][Algebra ℂ R][Algebra ℂ B]
    [Algebra A R][Algebra A B][IsScalarTower ℂ A R][IsScalarTower ℂ A B]
    {S:Schemes.Space}[Smooth S.hom][CompactSpace S.left][Algebra.FiniteType ℂ R]
    (g:S⟶affine A){I:Ideal R}{n m:ℕ}{P:Poles B n}{M:Marks P m}{u:T A R B →ₐ[B]P.Ring}
    (f:affine B⟶S),f≫g=map A B → ∀[Smooth (affine B).hom][IsProper f.left][AlgebraicGeometry.Etale f.left],
      Function.Surjective f.left → Data I M u → Ready R g I

theorem verified : Claims:=⟨@Fiber.radical,@ready⟩

end d41summary

end
end SharpPeriods.BoundaryAffine
