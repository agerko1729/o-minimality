module

public import PeriodBoundaryRebase.Marks

@[expose] public section

/-!
# Recovery of the original system after adding isolated marks and changing the base
-/

namespace SharpPeriods.BoundaryRebase

open Set Function Topology CategoryTheory AlgebraicGeometry RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## Cartesian projection on the ambient and marked points
-/

section d73base

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (affine Point along pr₁ pr₂ pullMap join join_fst join_snd)
open BoundaryAffine (bijective relative)
open Schemes (specMap cut)
open BoundaryAffine (T inc site under map right p j)
open BoundarySupport (mark)
open DeligneExcision (UniqueAway)
open MarkedScheme (Pt atPt)
variable {A R C:Type}[CommRing A][CommRing R][CommRing C][Algebra ℂ A][Algebra ℂ R][Algebra ℂ C]
  [Algebra A R][Algebra A C][IsScalarTower ℂ A R][IsScalarTower ℂ A C]
open BoundaryAffine.Fiber (Q quot)
open BoundaryRelative (Closed Ready Peel)
open DeligneRationalCurves (Points locus)
open scoped TensorProduct AffineRings
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed BoundaryDeleting.finite_tensor
open BoundaryIntrinsic (Realized)
open BoundaryAgreement (Model Condition)
open BoundaryDeleting (Stable)
open BoundaryPinching (Arrow)
open BoundaryIsolated (Extra)
open BoundaryDeleting (through_right through_left inverse down)
open BoundaryIntrinsic (closed projection)
variable {S:Schemes.Space}(g:S⟶affine C)(I:Ideal R)
local notation "Z" => T A R C
local notation "V" => mark A R C I
local notation "G" => g≫map A C
local notation "q" => down (A:=A) (R:=R) g

theorem base:q≫p R G=p Z g:=through_right _ _ _ _ g (BoundaryAffine.square ..)
theorem projects:q≫pr₁ (map A R) G=pr₁ (map C Z) g≫BoundaryAffine.project A R C:=
  through_left _ _ _ _ g (BoundaryAffine.square ..)

theorem full:range (along (j Z g V))=along q ⁻¹' range (along (j R G I)):=by
  ext a
  change a∈range (along (pullMap _ _ _)) ↔ along q a∈range (along (pullMap _ _ _))
  rw [BoundaryAffine.relative,BoundaryAffine.relative]
  have d:=congrArg (fun s=>along s a) (projects (A:=A) (R:=R) g)
  rw [Schemes.along_comp q _,Schemes.along_comp (pr₁ (map C Z) g) _,comp_apply,comp_apply] at d
  rw [d]
  exact inverse (right A R C) I _

theorem unique:UniqueAway (DeligneModification.map q) (range (along (j R G I))):=
  fun y _=>(bijective q).existsUnique y

end d73base

/-!
## The base-changed tensor coordinates on a reduced fiber
-/

section d73ring

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (affine Point along pr₁ pr₂ pullMap join join_fst join_snd)
open BoundaryAffine (bijective relative)
open Schemes (specMap cut)
open BoundaryAffine (T inc site under map right p j)
open BoundarySupport (mark)
open DeligneExcision (UniqueAway)
open MarkedScheme (Pt atPt)
variable {A R C:Type}[CommRing A][CommRing R][CommRing C][Algebra ℂ A][Algebra ℂ R][Algebra ℂ C]
  [Algebra A R][Algebra A C][IsScalarTower ℂ A R][IsScalarTower ℂ A C]
open BoundaryAffine.Fiber (Q quot)
open BoundaryRelative (Closed Ready Peel)
open DeligneRationalCurves (Points locus)
open scoped TensorProduct AffineRings
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed BoundaryDeleting.finite_tensor
open BoundaryIntrinsic (Realized)
open BoundaryAgreement (Model Condition)
open BoundaryDeleting (Stable)
open BoundaryPinching (Arrow)
open BoundaryIsolated (Extra)
open BoundaryDeleting (through_right through_left inverse down)
open BoundaryIntrinsic (closed projection)
variable {S:Schemes.Space}(g:S⟶affine C)(I:Ideal R)
local notation "Z" => T A R C
local notation "V" => mark A R C I
local notation "G" => g≫map A C
local notation "q" => down (A:=A) (R:=R) g
variable [Smooth S.hom](x:Point S)
local notation "K" => Q R (along G x)
local notation "L" => Q Z (along g x)
local notation "r" => quot R (along G x)
local notation "s" => quot Z (along g x)
local notation "H" => site R G I x
local notation "U" => site Z g V x
abbrev toRing:R→ₐ[ℂ]L:=(s).comp (right A R C)
local notation "m" => toRing (A:=A) (R:=R) g x

omit [Smooth S.hom] in
theorem surjective:Surjective m:=by
  have im (v:Z):s v∈(m).range:=by
    induction v using TensorProduct.inductionOn with
    | add a b ha hb=>rw [map_add];exact (m).range.add_mem ha hb
    | tmul a b=>
      have eqn:a ⊗ₜ[A] b=a • right A R C b:=by
        change _=a • (1:C) ⊗ₜ[A] b
        rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rw [eqn,Algebra.smul_def,map_mul]
      change s (inc C Z a)*_∈(m).range
      rw [BoundaryAffine.Fiber.constant]
      exact (m).range.mul_mem ((m).range.algebraMap_mem _) ⟨b,rfl⟩
  intro y
  obtain ⟨v,rfl⟩:=Ideal.Quotient.mk_surjective y
  exact im v

def downstairs:(family (p Z g) (j Z g V)).bundle.space x→(family (p R G) (j R G I)).bundle.space x:=
  fun v=>⟨along q v.val,
    ((congrFun (Schemes.along_comp _ _).symm _).trans
    ((congrArg (fun u=>along u v.val) (base (A:=A) (R:=R) g)).trans v.2))⟩

set_option maxHeartbeats 600000 in
theorem point (v:(family (p Z g) (j Z g V)).bundle.space x):
    along (specMap m) ((U).h v)=along (specMap r) ((H).h (downstairs (A:=A) g I x v)):=by
  have d:=congrArg (fun u=>along u v.val) (projects (A:=A) (R:=R) g)
  rw [Schemes.along_comp q _,Schemes.along_comp (pr₁ (map C Z) g) _,comp_apply,comp_apply] at d
  have e:specMap m=specMap s≫BoundaryAffine.project A R C:=by
    unfold toRing
    rw [Schemes.spec_comp]
  let c:=along (BoundaryAffine.project A R C)
  have k (a:Pt L):along (specMap m) a=c (along (specMap s) a):=by
    rw [e,Schemes.along_comp (specMap s)]
    rfl
  exact (k _).trans ((congrArg c (projection Z g V x v)).trans
    (d.symm.trans (projection R G I x (downstairs (A:=A) g I x v)).symm))

include I in
theorem ker:BoundaryAffine.Fiber.ideal R (along G x) ≤ RingHom.ker m:=by
  intro v hv
  change s (right A R C v)=0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  refine Ideal.mem_iInf.mpr fun z=>?_
  obtain ⟨a,rfl⟩:=(BoundaryAffine.Fiber.homeo Z (along g x)).surjective z
  obtain ⟨w,rfl⟩:=(U).h.surjective a
  have hh:=congrArg atPt (point (A:=A) g I x w)
  erw [MarkedScheme.along,MarkedScheme.along] at hh
  change atPt (along (specMap s) ((U).h w)) _=0
  erw [MarkedScheme.along]
  change ((atPt ((U).h w)).comp m) v=0
  let a':=atPt ((H).h (downstairs (A:=A) g I x w))
  exact (DFunLike.congr_fun hh v).trans ((congrArg a' (show r v=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hv)).trans (map_zero a'))

end d73ring

/-!
## The algebraic reduced-fiber map and its actual action on points
-/

section d73peel

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (affine Point along pr₁ pr₂ pullMap join join_fst join_snd)
open BoundaryAffine (bijective relative)
open Schemes (specMap cut)
open BoundaryAffine (T inc site under map right p j)
open BoundarySupport (mark)
open DeligneExcision (UniqueAway)
open MarkedScheme (Pt atPt)
variable {A R C:Type}[CommRing A][CommRing R][CommRing C][Algebra ℂ A][Algebra ℂ R][Algebra ℂ C]
  [Algebra A R][Algebra A C][IsScalarTower ℂ A R][IsScalarTower ℂ A C]
open BoundaryAffine.Fiber (Q quot)
open BoundaryRelative (Closed Ready Peel)
open DeligneRationalCurves (Points locus)
open scoped TensorProduct AffineRings
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed BoundaryDeleting.finite_tensor
open BoundaryIntrinsic (Realized)
open BoundaryAgreement (Model Condition)
open BoundaryDeleting (Stable)
open BoundaryPinching (Arrow)
open BoundaryIsolated (Extra)
open BoundaryDeleting (through_right through_left inverse down)
open BoundaryIntrinsic (closed projection)
variable {S:Schemes.Space}(g:S⟶affine C)(I:Ideal R)
local notation "Z" => T A R C
local notation "V" => mark A R C I
local notation "G" => g≫map A C
local notation "q" => down (A:=A) (R:=R) g
variable [Smooth S.hom](x:Point S)
local notation "K" => Q R (along G x)
local notation "L" => Q Z (along g x)
local notation "r" => quot R (along G x)
local notation "s" => quot Z (along g x)
local notation "H" => site R G I x
local notation "U" => site Z g V x
local notation "m" => toRing (A:=A) (R:=R) g x
local notation "l" => downstairs (A:=A) g I x
def specialize:K→ₐ[ℂ]L:=Ideal.Quotient.liftₐ _ m (fun _ hv=>ker (A:=A) g I x hv)
local notation "f" => specialize (A:=A) g I x
theorem comp:(f).comp r=m:=AlgHom.ext fun _=>rfl

theorem commute (v:(family (p Z g) (j Z g V)).bundle.space x):
    along (specMap f) ((U).h v)=(H).h (l v):=by
  have :IsClosedImmersion (specMap r).left:=DeligneNormalization.cut_closed _
  apply Schemes.along_inj (specMap r)
  have e:specMap f≫specMap r=specMap m:=(Schemes.spec_comp f r).symm.trans (congrArg specMap (comp (A:=A) g I x))
  exact (congrFun (Schemes.along_comp (specMap f) (specMap r)).symm _).trans
    ((congrArg (fun u=>along u ((U).h v)) e).trans (point (A:=A) g I x v))

theorem peel:Peel f (U).marking (H).marking where
  surj v:=by
    obtain ⟨w,rfl⟩:=surjective (A:=A) (R:=R) g x v
    exact ⟨r w,rfl⟩
  closed:=closed R G I x
  locus:=by
    ext a
    obtain ⟨v,rfl⟩:=(U).h.surjective a
    change (U).h v∈(U).marking ↔ along (specMap f) ((U).h v)∈(H).marking
    have he:=Set.ext_iff.mp (full (A:=A) g I) v.val
    exact ((U).marked v).symm.trans (he.trans (((H).marked (l v)).trans
      (iff_of_eq (congrArg (fun z=>z∈(H).marking) (commute (A:=A) g I x v).symm))))
  onto:=by
    intro y hy
    obtain ⟨a,rfl⟩:=(H).h.surjective y
    obtain ⟨v,hv,_⟩:=unique (A:=A) g I a.val (mt ((H).marked a).mp hy)
    have w:along (p Z g) v=x:=by
      rw [←base (A:=A) (R:=R) g,Schemes.along_comp]
      exact (congrArg (along (p R G)) hv).trans a.prop
    let b:(family (p Z g) (j Z g V)).bundle.space x:=⟨v,w⟩
    exact ⟨(U).h b,(commute (A:=A) g I x b).trans (congrArg (H).h (Subtype.ext hv))⟩

end d73peel

/-!
## Recovery of the original system after adding isolated marks and changing the base
-/

section d73res

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric
open Schemes (affine Point along pr₁ pr₂ pullMap join join_fst join_snd)
open BoundaryAffine (bijective relative)
open Schemes (specMap cut)
open BoundaryAffine (T inc site under map right p j)
open BoundarySupport (mark)
open DeligneExcision (UniqueAway)
open MarkedScheme (Pt atPt)
variable {A R C:Type}[CommRing A][CommRing R][CommRing C][Algebra ℂ A][Algebra ℂ R][Algebra ℂ C]
  [Algebra A R][Algebra A C][IsScalarTower ℂ A R][IsScalarTower ℂ A C]
open BoundaryAffine.Fiber (Q quot)
open BoundaryRelative (Closed Ready Peel)
open DeligneRationalCurves (Points locus)
open scoped TensorProduct AffineRings
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed BoundaryDeleting.finite_tensor
open BoundaryIntrinsic (Realized)
open BoundaryAgreement (Model Condition)
open BoundaryDeleting (Stable)
open BoundaryPinching (Arrow)
open BoundaryIsolated (Extra)
open BoundaryDeleting (through_right through_left inverse down)
open BoundaryIntrinsic (closed projection)
variable {S:Schemes.Space}(g:S⟶affine C)(I:Ideal R)
local notation "Z" => T A R C
local notation "V" => mark A R C I
local notation "G" => g≫map A C
local notation "q" => down (A:=A) (R:=R) g
variable [Smooth S.hom](x:Point S)
local notation "K" => Q R (along G x)
local notation "L" => Q Z (along g x)
local notation "r" => quot R (along G x)
local notation "s" => quot Z (along g x)
local notation "H" => site R G I x
local notation "U" => site Z g V x

variable [CompactSpace S.left][IsSeparated S.hom]
  [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ C]
  (a:Stable R (g≫map A C) I)(b:Stable (T A R C) g (mark A R C I))
local notation "M" => model R G I a
local notation "N" => model Z g V b
open BoundaryExcision (Change)

def change:Change (M).pair (N).pair:=by
  let m:(N).pair.X⟶(M).pair.X:=q
  have :UniversallyClosed m.left:=inferInstanceAs (UniversallyClosed (q).left)
  exact Change.ofScheme m (base (A:=A) (R:=R) g) (full (A:=A) g I) (unique (A:=A) g I)
local notation "f" => Change.arrow (change (A:=A) g I a b)

theorem condition:Condition M N f:=by
  have :IsSeparated (M).pair.X.hom:=BoundaryDeleting.separated R G
  have :IsSeparated (N).pair.X.hom:=BoundaryDeleting.separated Z g
  refine ⟨(change g I a b).removes.excises 1,?_⟩
  intro y
  let t:=specialize (A:=A) g I y
  let v:=(peel (A:=A) g I y).valid
  exact ⟨t,v,BoundaryAgreement.square M N f y t v (fun z=>(commute (A:=A) g I y z).symm)⟩

include a in
theorem rebase (h:Realized Z g V):Realized R G I:=by
  let b:=h.choose
  have e:Model.Data (model Z g V b):=Model.data _ h
  have d:Model.Data M:=fun y=>(peel (A:=A) g I y).ready (e y)
  exact (BoundaryAgreement.result _ _ _ d e (condition g I a b)).mpr h

def Claims:Prop:=∀{A R C:Type}[CommRing A][CommRing R][CommRing C][Algebra ℂ A][Algebra ℂ R][Algebra ℂ C]
  [Algebra A R][Algebra A C][IsScalarTower ℂ A R][IsScalarTower ℂ A C]
  [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ C]
  {S:Schemes.Space}[Smooth S.hom][CompactSpace S.left][IsSeparated S.hom]
  (g:S⟶affine C)(I:Ideal R)(J:Ideal (T A R C)),
  Stable R (g≫map A C) I → Stable (T A R C) g (mark A R C I) →
  Extras (T A R C) g (mark A R C I) J → Realized (T A R C) g J → Realized R (g≫map A C) I

theorem verified:Claims:=fun g I _ a b e h=>rebase g I a (unmark _ g _ _ e b h)

end d73res

end
end SharpPeriods.BoundaryRebase
