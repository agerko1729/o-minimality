module

public import PeriodBoundaryIntrinsic.Fibers

@[expose] public section

/-!
# Intrinsic admissibility for rational unmarked components
-/

namespace SharpPeriods.BoundaryIntrinsic

open Set Function Filter Topology CategoryTheory AlgebraicGeometry RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## Identification of the two geometric pullbacks and the transported flags
-/

section d62square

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
open BoundaryDeleting (Stable System Computed comparison change)
variable [CompactSpace S.left][IsSeparated S.hom][Algebra.FiniteType ℂ C][Algebra.FiniteType ℂ R]
variable (a:Stable R (g≫map A C) I)
  (b:BoundaryAffine.Product (support (mark A R C I)) g (retained (T A R C) (mark A R C I)))
local notation "f" => specialize (A:=A) g I x
local notation "w" => peel (A:=A) g I x
local notation "c" => BoundaryExcision.Change.arrow (change g I a b)
local notation "e" => BoundaryExcision.Comparison.e (comparison g I a b) x
local notation "d" => LinearEquiv.symm (Peel.compare w)
local notation "P" => family (p R G) (j R G I)
local notation "B" => family (p Y g) (j Y g J)
open DeligneRationalCurves (move)
omit [IsSeparated S.hom] in
theorem square:(c).pair x≫(H).iso.hom=(U).iso.hom≫move f (w).valid:=by
  let t':(P).bundle.fiber x ≅ DeligneExcision.pair (H).marking:=DeligneExcision.iso (H).h (H).marked
  let s':(B).bundle.fiber x ≅ DeligneExcision.pair (U).marking:=DeligneExcision.iso (U).h (U).marked
  have h:(c).map x≫t'.hom=s'.hom≫move f (w).valid:=by
    apply Cycles.Transport.pair_ext
    ext u
    exact (commute g I x u).symm
  change (((B).iso x).hom≫(c).map x≫((P).iso x).inv)≫((P).iso x).hom≫t'.hom=
    (((B).iso x).hom≫s'.hom)≫move f (w).valid
  erw [Category.assoc,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,h]
  rfl

theorem inter (v:BoundaryCanonical.Vec (U).marking):
    e ((U).compare v)=(H).compare (d v):=by
  have t':=BettiModel.compound ((c).pair x) (H).iso.hom 1 (d v)
  erw [square,BettiModel.compound] at t'
  have q:pull 1 (move f (w).valid) (d v)=v:=(w).compare.apply_symm_apply v
  erw [q] at t'
  exact (e).eq_symm_apply.mp t'
theorem image (v:BoundaryCanonical.Sub (U).marking):
    (v.map (U).compare.toLinearMap).map (e).toLinearMap=
    (v.map (d).toLinearMap).map (H).compare.toLinearMap:=by
  ext z
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨_,⟨u,hu,rfl⟩,(inter g I x a b _).symm⟩
  rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
  exact ⟨_,⟨u,hu,rfl⟩,inter g I x a b _⟩

end d62square

/-!
## Intrinsic computation on every original geometric fiber
-/

section d62can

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
open BoundaryDeleting (Stable System Computed comparison change)
variable [CompactSpace S.left][IsSeparated S.hom][Algebra.FiniteType ℂ C][Algebra.FiniteType ℂ R]
variable (a:Stable R (g≫map A C) I)
  (b:BoundaryAffine.Product (support (mark A R C I)) g (retained (T A R C) (mark A R C I)))
local notation "f" => specialize (A:=A) g I x
local notation "w" => peel (A:=A) g I x
local notation "c" => BoundaryExcision.Change.arrow (change g I a b)
local notation "e" => BoundaryExcision.Comparison.e (comparison g I a b) x
local notation "d" => LinearEquiv.symm (Peel.compare w)
local notation "P" => family (p R G) (j R G I)
local notation "B" => family (p Y g) (j Y g J)
open DeligneRationalCurves (move)
open AdmissibleGraded (level)
open BoundaryMixed (weights)
open MarkedWeights (centers)
theorem canonical (T':System R G I a)(z:Computed g I a T'):Canonical R G I a T':=by
  obtain ⟨u,B',hq,hb⟩:=z
  intro y
  obtain ⟨w',hw'⟩:=hb y
  let r':=BoundaryRelative.ready w'
  let v:=peel (A:=A) g I y
  let z':=v.ready r'
  let e':=(comparison g I a u).e y
  let A':=site R G I y
  let C':=site Y g J y
  have k' (k:ℤ):level (weights B' y) centers k=(r'.mixed.W k).map C'.compare.toLinearMap ∧
      B'.G k y=(r'.mixed.F k).map C'.compare.toLinearMap:=by
    rw [show r'.mixed=w'.mixed from BoundaryRelative.agrees w']
    exact hw' k
  have p' (k:ℤ):level (weights T' y) centers k=(level (weights B' y) centers k).map e'.toLinearMap:=by
    simp only [level,Submodule.map_iSup,weights,MixedFlags.betti,hq.1]
    rfl
  have a' (X:BoundaryCanonical.Sub C'.marking)(Y':BoundaryCanonical.Sub A'.marking)
      (z'':X.map v.compare.symm.toLinearMap=Y'):
      (X.map C'.compare.toLinearMap).map e'.toLinearMap=Y'.map A'.compare.toLinearMap:=
    (image g I y a u X).trans (congrArg (fun n=>Submodule.map A'.compare.toLinearMap n) z'')
  refine ⟨z',fun k=>?_⟩
  obtain ⟨l₁,l₂⟩:=v.computes z' r' k
  obtain ⟨n,m'⟩:=k' k
  exact ⟨(p' k).trans ((congrArg _ n).trans (a' _ _ l₁)),
    (hq.2 k y).trans ((congrArg _ m').trans (a' _ _ l₂))⟩

end d62can

/-!
## Uniqueness of the filtrations from the original affine pair
-/

section d62uni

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
open BoundaryDeleting (Stable System)
variable [CompactSpace S.left][Algebra.FiniteType ℂ R]
variable (a:Stable R g I){T U:System R g I a}

theorem unique (ha:Canonical R g I a T)(hb:Canonical R g I a U):T.W=U.W ∧ T.G=U.G:=by
  constructor
  · funext i y
    fin_cases i
    · exact (T.graded.first y).trans (U.graded.first y).symm
    · obtain ⟨t,ht⟩:=ha y
      obtain ⟨u,hu⟩:=hb y
      have e:=(ht 0).1.trans (hu 0).1.symm
      rw [BoundaryRational.level_zero,BoundaryRational.level_zero] at e
      exact e
    exact (T.graded.last y).trans (U.graded.last y).symm
  funext k y
  exact ((ha y).choose_spec k).2.trans ((hb y).choose_spec k).2.symm

variable [IsSeparated S.hom]
theorem explains (h:BoundaryOff.Explained A R I g a T):Canonical R g I a T:=by
  obtain ⟨C,_,_,_,_,_,t,rfl,b,V,hq,he⟩:=h
  exact eq_of_heq he ▸ canonical t I b V hq

theorem computes (h:BoundaryOff.Ready A R I g):Realized R g I:=by
  obtain ⟨b,V,hV,r⟩:=h
  exact ⟨b,V,hV,explains R g I b r⟩

end d62uni

/-!
## Intrinsic admissibility for rational unmarked components
-/

section d62cert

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
open BoundaryOff (Family At)
open RelativeBetti.Geometric (Piece Partition Selectable)
variable {S:Schemes.Space}{ι:Type}[Fintype ι](D:ι→Family S)
def All (U:Piece S):=∀i,Realized (D i).R (U.enter≫(D i).map) (D i).I

variable [LocallyOfFiniteType S.hom][CompactSpace S.left]
  (W:TopologicalSpace.Closeds S.left){H:Set S.left→Prop}
theorem many (h:∀i,(D i).Test)(e:Selectable H):
    ∃P:Partition S W,∀U∈P.pieces,All D U ∧ H U.support:=by
  obtain ⟨P,hP⟩:=BoundaryOff.many D W h e
  exact ⟨P,fun U hu=>⟨fun i=>computes _ _ _ ((hP U hu).1 i),(hP U hu).2⟩⟩

variable (A R)[Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ A](J:Finset (Ideal R))
theorem affine_pairs (h:∀I∈J,∀x,At A R I x):
    ∃P:Partition (affine A) univ,∀U∈P.pieces,∀I∈J,Realized R U.enter I:=by
  obtain ⟨P,hP⟩:=BoundaryOff.affine_pairs A R J h
  exact ⟨P,fun U hu I hi=>computes _ _ _ (hP U hu I hi)⟩

structure Claims:Prop where
  joint:∀{S:Schemes.Space}{ι:Type}[Fintype ι](D:ι→Family S)[LocallyOfFiniteType S.hom][CompactSpace S.left]
    (W:TopologicalSpace.Closeds S.left){H:Set S.left→Prop},(∀i,(D i).Test) → Selectable H →
    ∃P:Partition S W,∀U∈P.pieces,All D U ∧ H U.support
  affine: ∀(A R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
    [Algebra A R][IsScalarTower ℂ A R][Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ A](J:Finset (Ideal R)),
    (∀I∈J,∀x,At A R I x) → ∃P:Partition (Schemes.affine A) univ,∀U∈P.pieces,∀I∈J,Realized R U.enter I
  uniqueness:∀{A:Type}(R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R][Algebra A R][IsScalarTower ℂ A R]
    {S:Schemes.Space}[Smooth S.hom](g:S⟶Schemes.affine A)(I:Ideal R)[CompactSpace S.left][Algebra.FiniteType ℂ R]
    (a:BoundaryDeleting.Stable R g I){T U:BoundaryDeleting.System R g I a},
    Canonical R g I a T→Canonical R g I a U→T.W=U.W ∧ T.G=U.G

theorem verified:Claims:=⟨@many,@affine_pairs,@unique⟩

end d62cert

end
end SharpPeriods.BoundaryIntrinsic
