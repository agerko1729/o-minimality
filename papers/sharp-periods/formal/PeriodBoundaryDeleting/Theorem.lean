module

public import PeriodBoundaryDeleting.Immersion
public import PeriodBoundaryExcision.Theorem

@[expose] public section

/-!
# The original family retains the two-step admissible variation
-/

namespace SharpPeriods.BoundaryDeleting

open Set Function Filter Topology CategoryTheory AlgebraicGeometry

set_option autoImplicit false

noncomputable section

/-!
## Stable families of relative affine cohomology in degree one
-/

section d59pair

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
open GeometricPeriods (Pair)
open BoundaryMixed (Both)
open MixedFlags (Accepted)
open RelativeBetti (family)
open BoundaryExcision (Change)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {S:Schemes.Space}[Smooth S.hom][CompactSpace S.left][Algebra.FiniteType ℂ R]
  (g:S⟶affine A)(I:Ideal R)
variable (R)
abbrev Stable:=RelativeBetti.Local.Stable (family (p R g) (j R g I))
def pair (a:Stable R g I) : Pair S where
  X:=Schemes.pull (map A R) g
  Y:=Schemes.pull (cut I≫map A R) g
  p:=p R g
  i:=j R g I
  degree:=1
  stable:=a
abbrev System (a:Stable R g I):=MixedFlags.System (pair R g I a) 2 (TateVariation.weight MarkedVariation.a)
def Admissible (a:Stable R g I)(T:System R g I a):Prop:=
  ∀d(D:PerversePeriods.Realization (pair R g I a) d),Accepted T D ∧ Both T D

omit [Smooth S.hom][CompactSpace S.left][Algebra.FiniteType ℂ R] in
theorem separated [IsSeparated S.hom]:IsSeparated (Schemes.pull (map A R) g).hom:=by
  rw [←(pr₂ (map A R) g).w]
  infer_instance

instance [IsSeparated S.hom](a:Stable R g I):IsSeparated (pair R g I a).X.hom:=separated R g
instance [IsSeparated S.hom](a:BoundaryAffine.Product R g I):IsSeparated (BoundaryAffine.pair R g I a).X.hom:=separated R g

end d59pair

/-!
## Transfer of the mixed system through the proper modification
-/

section d59del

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
open GeometricPeriods (Pair)
open BoundaryMixed (Both)
open MixedFlags (Accepted)
open RelativeBetti (family)
open BoundaryExcision (Change)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable [Smooth S.hom][CompactSpace S.left][IsSeparated S.hom]
  [Algebra.FiniteType ℂ C][Algebra.FiniteType ℂ R]
local instance finite_tensor:Algebra.FiniteType ℂ Z:=by
  have:=Algebra.FiniteType.of_restrictScalars_finiteType ℂ A R
  exact Algebra.FiniteType.trans (S:=C) inferInstance inferInstance

variable (a:Stable R (g≫map A C) I)
  (b:BoundaryAffine.Product (support (mark A R C I)) g (retained (T A R C) (mark A R C I)))
local notation "P" => pair R G I a
local notation "Q" => BoundaryAffine.pair W g J b
def change:Change P Q:=by
  let m:(Q).X ⟶ (P).X:=arrow (A:=A) g I
  have :UniversallyClosed m.left:=inferInstanceAs (UniversallyClosed (arrow (A:=A) g I).left)
  exact Change.ofScheme m (base g I) (full g I) (unique g I)
abbrev comparison:=(change g I a b).comparison rfl

def Computed (T:System R G I a):Prop:=∃(c:BoundaryAffine.Product W g J)(U:BoundaryAffine.System W g J c),
    (comparison g I a c).Transfers U T ∧
    ∀y,∃r:BoundaryCanonical.Ready (BoundaryAffine.site W g J y).marking,∀k:ℤ,
      AdmissibleGraded.level (BoundaryMixed.weights U y) MarkedWeights.centers k=BoundaryUnion.W r k ∧ U.G k y=BoundaryUnion.G r k

theorem descends (z:BoundaryAtlas.Ready W g J):∃T:System R G I a,Computed g I a T ∧ Admissible R G I a T:=by
  obtain ⟨b,U,u,h'⟩:=z
  let E:=PerversePeriods.canonical (BoundaryAffine.pair W g J b) 0
  obtain ⟨T,hT,g'⟩:=(comparison g I a b).transfer U E (u 0 E).1
  exact ⟨T,⟨b,U,hT,h'⟩,fun d D=>⟨(g' d D).1,(g' d D).2.mpr (u 0 E).2⟩⟩

end d59del

/-!
## The original family retains the two-step admissible variation
-/

section d59end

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
open GeometricPeriods (Pair)
open BoundaryMixed (Both)
open MixedFlags (Accepted)
open RelativeBetti (family)
open BoundaryExcision (Change)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable [Smooth S.hom][CompactSpace S.left][IsSeparated S.hom]
  [Algebra.FiniteType ℂ C][Algebra.FiniteType ℂ R]
attribute [local instance] finite_tensor

def Claims:Prop:=∀{A R C:Type}[CommRing A][CommRing R][CommRing C][Algebra ℂ A][Algebra ℂ R][Algebra ℂ C]
  [Algebra A R][Algebra A C][IsScalarTower ℂ A R][IsScalarTower ℂ A C]
  {S:Schemes.Space}(g:S⟶affine C)(I:Ideal R)[Smooth S.hom][CompactSpace S.left][IsSeparated S.hom]
  [Algebra.FiniteType ℂ C][Algebra.FiniteType ℂ R](a:Stable R (g≫map A C) I),
  BoundaryAtlas.Ready (support (mark A R C I)) g (retained (T A R C) (mark A R C I)) →
    ∃T:System R (g≫map A C) I a,Computed g I a T ∧ Admissible R (g≫map A C) I a T

theorem verified:Claims:=@descends

end d59end

end
end SharpPeriods.BoundaryDeleting
