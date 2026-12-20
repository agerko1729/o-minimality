module

public import PeriodBoundaryOff.Theorem
public import PeriodBoundaryRelative.Theorem

@[expose] public section

/-!
# The intrinsic comparison on the original reduced fiber
-/

namespace SharpPeriods.BoundaryIntrinsic

open Set Function Filter Topology CategoryTheory AlgebraicGeometry RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## The marking on the affine reduced fiber
-/

section d62site

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (affine Point along pr₁ pr₂ pullMap join join_fst join_snd)
open BoundaryAffine (bijective relative)
open Schemes (specMap cut)
open BoundaryAffine (T inc site under map right p j)
open BoundarySupport (mark support ideal retained)
open DeligneExcision (UniqueAway)
open MarkedScheme (Pt atPt)
variable {A R C:Type}[CommRing A][CommRing R][CommRing C][Algebra ℂ A][Algebra ℂ R][Algebra ℂ C]
  [Algebra A R][Algebra A C][IsScalarTower ℂ A R][IsScalarTower ℂ A C]
open BoundaryAffine.Fiber (Q quot)
open BoundaryRelative (Closed Ready Peel)
open DeligneRationalCurves (Points locus)
open scoped TensorProduct AffineRings
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed BoundaryDeleting.finite_tensor
variable {S:Schemes.Space}[Smooth S.hom](R)(g:S⟶affine A)(I:Ideal R)(x:Point S)
local notation "H" => site R g I x
local notation "f" => quot R (along g x)
theorem projection (z:(family (p R g) (j R g I)).bundle.space x):
    along (specMap f) ((H).h z)=along (pr₁ (map A R) g) z.val:=
  congrArg Subtype.val ((BoundaryAffine.Fiber.homeo R (along g x)).apply_symm_apply
    ((Schemes.geometric (map A R) (cut I) g).point x z))

theorem marking:(H).marking=locus (I.map (f).toRingHom):=by
  ext y
  obtain ⟨z,rfl⟩:=(H).h.surjective y
  rw [←(H).marked]
  change z.val∈range (along (pullMap _ _ _)) ↔ _∈range (along (cut _))
  rw [BoundaryAffine.relative]
  exact (iff_of_eq (congrArg (fun z=>z∈range (along (cut I))) (projection R g I x z).symm)).trans (BoundaryDeleting.inverse f I ((H).h z)).symm

theorem closed:Closed (H).marking:=⟨_,(marking R g I x).symm⟩

end d62site

/-!
## The geometric modification induces a surjection of reduced fiber algebras
-/

section d62ring

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (affine Point along pr₁ pr₂ pullMap join join_fst join_snd)
open BoundaryAffine (bijective relative)
open Schemes (specMap cut)
open BoundaryAffine (T inc site under map right p j)
open BoundarySupport (mark support ideal retained)
open DeligneExcision (UniqueAway)
open MarkedScheme (Pt atPt)
variable {A R C:Type}[CommRing A][CommRing R][CommRing C][Algebra ℂ A][Algebra ℂ R][Algebra ℂ C]
  [Algebra A R][Algebra A C][IsScalarTower ℂ A R][IsScalarTower ℂ A C]
open BoundaryAffine.Fiber (Q quot)
open BoundaryRelative (Closed Ready Peel)
open DeligneRationalCurves (Points locus)
open scoped TensorProduct AffineRings
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed BoundaryDeleting.finite_tensor
variable {S:Schemes.Space}[Smooth S.hom](g:S⟶affine C)(I:Ideal R)(x:Point S)
local notation "Z" => T A R C
local notation "V" => mark A R C I
local notation "Y" => support V
local notation "J" => retained Z V
local notation "G" => g≫map A C
local notation "K" => Q R (along G x)
local notation "L" => Q Y (along g x)
local notation "r" => quot R (along G x)
local notation "s" => quot Y (along g x)
local notation "t" => Ideal.Quotient.mkₐ ℂ (ideal V)
local notation "H" => site R G I x
local notation "U" => site Y g J x
abbrev toRing:R→ₐ[ℂ]L:=(s).comp ((t).comp (right A R C))
local notation "m" => toRing (A:=A) g I x

omit [Smooth S.hom] in
theorem surjective:Surjective m:=by
  have im (v:Z):s (t v)∈(m).range:=by
    induction v using TensorProduct.inductionOn with
    | add a b ha hb=>rw [map_add,map_add];exact (m).range.add_mem ha hb
    | tmul a b=>
      have eqn:a ⊗ₜ[A] b=a • right A R C b:=by
        change _=a • (1:C) ⊗ₜ[A] b
        rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rw [eqn,Algebra.smul_def,map_mul,map_mul]
      have e:t (algebraMap C Z a)=inc C Y a:=Ideal.Quotient.mk_algebraMap C _ _
      rw [e,BoundaryAffine.Fiber.constant]
      exact (m).range.mul_mem ((m).range.algebraMap_mem _) ⟨b,rfl⟩
  intro y
  obtain ⟨v,rfl⟩:=Ideal.Quotient.mk_surjective y
  obtain ⟨u,rfl⟩:=Ideal.Quotient.mk_surjective v
  exact im u

def downstairs:(family (p Y g) (j Y g J)).bundle.space x→(family (p R G) (j R G I)).bundle.space x:=
  fun v=>⟨along (BoundaryDeleting.arrow (A:=A) g I) v.val,
    ((congrFun (Schemes.along_comp _ _).symm _).trans
    ((congrArg (fun u=>along u v.val) (BoundaryDeleting.base (A:=A) g I)).trans v.2))⟩

set_option maxHeartbeats 600000 in
theorem point (v:(family (p Y g) (j Y g J)).bundle.space x):
    along (specMap m) ((U).h v)=along (specMap r) ((H).h (downstairs (A:=A) g I x v)):=by
  have d:=congrArg (fun u=>along u v.val) (BoundaryDeleting.projects (A:=A) g I)
  rw [Schemes.along_comp (BoundaryDeleting.arrow (A:=A) g I) _,Schemes.along_comp (pr₁ (map C Y) g) _,
    Schemes.along_comp (cut (ideal V)) _,comp_apply,comp_apply,comp_apply] at d
  have e:specMap m=specMap s≫cut (ideal V)≫BoundaryAffine.project A R C:=by
    unfold toRing
    rw [Schemes.spec_comp,Schemes.spec_comp]
    rfl
  let c:=along (BoundaryAffine.project A R C) ∘ along (cut (ideal V))
  have k (a:Pt L):along (specMap m) a=c (along (specMap s) a):=by
    rw [e,Schemes.along_comp (specMap s),Schemes.along_comp (cut _)]
    rfl
  exact (k _).trans ((congrArg c (projection Y g J x v)).trans
    (d.symm.trans (projection R G I x (downstairs (A:=A) g I x v)).symm))

theorem ker:BoundaryAffine.Fiber.ideal R (along G x) ≤ RingHom.ker m:=by
  intro v hv
  change s (t (right A R C v))=0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  refine Ideal.mem_iInf.mpr fun z=>?_
  obtain ⟨a,rfl⟩:=(BoundaryAffine.Fiber.homeo Y (along g x)).surjective z
  obtain ⟨w,rfl⟩:=(U).h.surjective a
  have hh:=congrArg atPt (point (A:=A) g I x w)
  erw [MarkedScheme.along,MarkedScheme.along] at hh
  change atPt (along (specMap s) ((U).h w)) _=0
  erw [MarkedScheme.along]
  change ((atPt ((U).h w)).comp m) v=0
  let a':=atPt ((H).h (downstairs (A:=A) g I x w))
  exact (DFunLike.congr_fun hh v).trans ((congrArg a' (show r v=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hv)).trans (map_zero a'))

end d62ring

/-!
## Excision on the actual affine fibers
-/

section d62peel

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (affine Point along pr₁ pr₂ pullMap join join_fst join_snd)
open BoundaryAffine (bijective relative)
open Schemes (specMap cut)
open BoundaryAffine (T inc site under map right p j)
open BoundarySupport (mark support ideal retained)
open DeligneExcision (UniqueAway)
open MarkedScheme (Pt atPt)
variable {A R C:Type}[CommRing A][CommRing R][CommRing C][Algebra ℂ A][Algebra ℂ R][Algebra ℂ C]
  [Algebra A R][Algebra A C][IsScalarTower ℂ A R][IsScalarTower ℂ A C]
open BoundaryAffine.Fiber (Q quot)
open BoundaryRelative (Closed Ready Peel)
open DeligneRationalCurves (Points locus)
open scoped TensorProduct AffineRings
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed BoundaryDeleting.finite_tensor
variable {S:Schemes.Space}[Smooth S.hom](g:S⟶affine C)(I:Ideal R)(x:Point S)
local notation "Z" => T A R C
local notation "V" => mark A R C I
local notation "Y" => support V
local notation "J" => retained Z V
local notation "G" => g≫map A C
local notation "K" => Q R (along G x)
local notation "L" => Q Y (along g x)
local notation "r" => quot R (along G x)
local notation "s" => quot Y (along g x)
local notation "t" => Ideal.Quotient.mkₐ ℂ (ideal V)
local notation "H" => site R G I x
local notation "U" => site Y g J x
local notation "m" => toRing (A:=A) g I x
local notation "l" => downstairs (A:=A) g I x
def specialize:K→ₐ[ℂ]L:=Ideal.Quotient.liftₐ _ m (fun _ hv=>ker (A:=A) g I x hv)
local notation "f" => specialize (A:=A) g I x
theorem comp:(f).comp r=m:=AlgHom.ext fun _=>rfl

theorem commute (v:(family (p Y g) (j Y g J)).bundle.space x):
    along (specMap f) ((U).h v)=(H).h (l v):=by
  have :IsClosedImmersion (specMap r).left:=DeligneNormalization.cut_closed _
  apply Schemes.along_inj (specMap r)
  have e:specMap f≫specMap r=specMap m:=(Schemes.spec_comp f r).symm.trans (congrArg specMap (comp (A:=A) g I x))
  exact (congrFun (Schemes.along_comp (specMap f) (specMap r)).symm _).trans
    ((congrArg (fun u=>along u ((U).h v)) e).trans (point (A:=A) g I x v))

theorem peel:Peel f (U).marking (H).marking where
  surj v:=by
    obtain ⟨w,rfl⟩:=surjective (A:=A) g I x v
    exact ⟨r w,rfl⟩
  closed:=closed R G I x
  locus:=by
    ext a
    obtain ⟨v,rfl⟩:=(U).h.surjective a
    change (U).h v∈(U).marking ↔ along (specMap f) ((U).h v)∈(H).marking
    have he:=Set.ext_iff.mp (BoundaryDeleting.full (A:=A) g I) v.val
    exact ((U).marked v).symm.trans (he.trans (((H).marked (l v)).trans
      (iff_of_eq (congrArg (fun z=>z∈(H).marking) (commute (A:=A) g I x v).symm))))
  onto:=by
    intro y hy
    obtain ⟨a,rfl⟩:=(H).h.surjective y
    obtain ⟨v,hv,_⟩:=BoundaryDeleting.unique (A:=A) g I a.val (mt ((H).marked a).mp hy)
    have w:along (p Y g) v=x:=by
      rw [←BoundaryDeleting.base (A:=A) g I,Schemes.along_comp]
      exact (congrArg (along (p R G)) hv).trans a.prop
    let b:(family (p Y g) (j Y g J)).bundle.space x:=⟨v,w⟩
    exact ⟨(U).h b,(commute (A:=A) g I x b).trans (congrArg (H).h (Subtype.ext hv))⟩

end d62peel

/-!
## The intrinsic comparison on the original reduced fiber
-/

section d62form

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (affine Point along pr₁ pr₂ pullMap join join_fst join_snd)
open BoundaryAffine (bijective relative)
open Schemes (specMap cut)
open BoundaryAffine (T inc site under map right p j)
open BoundarySupport (mark support ideal retained)
open DeligneExcision (UniqueAway)
open MarkedScheme (Pt atPt)
variable {A R C:Type}[CommRing A][CommRing R][CommRing C][Algebra ℂ A][Algebra ℂ R][Algebra ℂ C]
  [Algebra A R][Algebra A C][IsScalarTower ℂ A R][IsScalarTower ℂ A C]
open BoundaryAffine.Fiber (Q quot)
open BoundaryRelative (Closed Ready Peel)
open DeligneRationalCurves (Points locus)
open scoped TensorProduct AffineRings
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed BoundaryDeleting.finite_tensor
variable {S:Schemes.Space}[Smooth S.hom](R)(g:S⟶affine A)(I:Ideal R)(x:Point S)
local notation "H" => site R g I x
local notation "f" => quot R (along g x)
open BoundaryDeleting (Stable System Admissible)
open AdmissibleGraded (level)
open BoundaryMixed (weights)
open MarkedWeights (centers)
variable [CompactSpace S.left][Algebra.FiniteType ℂ R](a:Stable R g I)(T':System R g I a)

def Canonical:Prop:=∀x:Point S,∃w:Ready (site R g I x).marking,∀k:ℤ,
    level (weights T' x) centers k=(w.mixed.W k).map (site R g I x).compare.toLinearMap ∧
    T'.G k x=(w.mixed.F k).map (site R g I x).compare.toLinearMap

def Realized:Prop:=∃(b:Stable R g I)(U:System R g I b),Admissible R g I b U ∧ Canonical R g I b U

end d62form

end
end SharpPeriods.BoundaryIntrinsic
