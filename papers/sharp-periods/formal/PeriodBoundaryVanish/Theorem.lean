module

public import PeriodBoundaryRecognition.Theorem

@[expose] public section

/-!
# Excision and higher relative cohomology on each reduced complex fiber
-/

namespace SharpPeriods.BoundaryVanish

open Set Function Topology CategoryTheory AlgebraicGeometry RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## Vanishing in all higher degrees from the normalized pair
-/

section d67zero

open scoped Classical Schemes AffineRings AlgebraicGeometry
open Schemes (Point affine along specMap)
open DeligneRationalCurves (Points move locus)
open BoundaryRelative (Ready Closed Peel intrinsic)
open BoundarySupport (Off)
open BoundaryCanonical (Probe)
open Cycles.Transport (pair)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {R:Type}[CommRing R][Algebra ℂ R]{V D:Set (Points R)}
def Higher {X:Type}[TopologicalSpace X](V:Set X):Prop:=
  ∀k,Subsingleton (Cohomology (pair V) (k+2))

theorem peel [Algebra.FiniteType ℂ R]{S:Type}[CommRing S][Algebra ℂ S][Algebra.FiniteType ℂ S]
    {U:Set (Points S)}{f:R→ₐ[ℂ]S}(h:Peel f U V)(t:Higher U):Higher V:=by
  intro k
  have:=t k
  exact (DeligneExcision.dual (move f h.valid) _ (h.excises _)).injective.subsingleton

theorem smaller (e:V⊆D)(d:D.Finite)(h:Higher D):Higher V:=by
  let _:=DeligneModification.hausdorff (affine R)
  have:=d.to_subtype
  have:=(d.subset e).to_subtype
  intro k
  have:=h k
  exact (DeligneExcision.dual (DeligneFiniteMarks.arrow e) _ (DeligneFiniteMarks.iso e k)).symm.injective.subsingleton

theorem covered {ι X:Type}[TopologicalSpace ι][DiscreteTopology ι][Fintype ι]
    [TopologicalSpace X][T1Space X]{C:ι→Probe R}(q:BoundaryCanonical.Cover C D X)(e:V⊆D):Higher V:=by
  apply smaller e q.finite_marking
  intro k
  let t:=(DeligneExcision.dual q.arrow _ (q.isIso (k+2))).trans (q.t.equiv (k+2))
  refine ⟨fun v w=>t.injective (funext fun i=>?_ )⟩
  exact (DeligneLineBetti.other (C i).M (by omega) (t v i)).trans
    (DeligneLineBetti.other (C i).M (by omega) (t w i)).symm

end d67zero

/-!
## Removing components contained in the closed marking
-/

section d67support

open scoped Classical Schemes AffineRings AlgebraicGeometry
open Schemes (Point affine along specMap)
open DeligneRationalCurves (Points move locus)
open BoundaryRelative (Ready Closed Peel intrinsic)
open BoundarySupport (Off)
open BoundaryCanonical (Probe)
open Cycles.Transport (pair)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {R:Type}[CommRing R][Algebra ℂ R]{V D:Set (Points R)}

variable (I:Ideal R)
open BoundarySupport (ideal support retained)
local notation "q" => Ideal.Quotient.mkₐ ℂ (ideal I)

theorem change:Peel q (locus (retained R I)) (locus I) where
  surj:=Ideal.Quotient.mk_surjective
  locus:=Set.ext fun z=>BoundaryDeleting.inverse q I z
  closed:=⟨I,rfl⟩
  onto _ h:=BoundaryDeleting.outside I h

variable [Algebra.FiniteType ℂ R]
theorem build (h:Off ℂ I):BoundaryBranches.Presentation ℂ (support I) ℂ (retained R I):=by
  apply BoundarySupport.obtain_data
  let f:=(Algebra.TensorProduct.lid ℂ R).symm
  have e:f.toAlgHom.toRingHom=BoundarySupport.into ℂ R ℂ:=by ext a;rfl
  unfold BoundarySupport.mark
  rw [←e]
  exact (BoundarySupport.off_iff f.toAlgHom f.surjective (BoundarySupport.injective_within _ f.injective I)).mpr h

theorem model (g:BoundaryBranches.Presentation ℂ R ℂ I):Higher (locus I):=by
  obtain ⟨ι,j,L,u,⟨a⟩⟩:=g
  let _:=j
  let _ : TopologicalSpace ι:=⊥
  let _ : DiscreteTopology ι:=⟨rfl⟩
  have :Smooth (affine ℂ).hom:=by
    change Smooth (Spec.map (𝟙 (CommRingCat.of ℂ)))
    rw [Spec.map_id]
    infer_instance
  let v:=𝟙 (affine ℂ)
  let f:=BoundaryAffine.map ℂ ℂ
  have e:f≫v=f:=Category.comp_id f
  let x:=specMap (AlgHom.id ℂ ℂ)
  let z:=a.actual v f e x
  exact peel (BoundaryDeligne.peel I v (along f x)) (covered z.cover BoundaryUnion.Model.inside)

theorem vanishing (h:Off ℂ I):Higher (locus I):=
  peel (change I) (model _ (build I h))

end d67support

/-!
## Excision and higher relative cohomology on each reduced complex fiber
-/

section d67sum

open scoped Classical Schemes AffineRings AlgebraicGeometry
open Schemes (Point affine along specMap)
open DeligneRationalCurves (Points move locus)
open BoundaryRelative (Ready Closed Peel intrinsic)
open BoundarySupport (Off)
open BoundaryCanonical (Probe)
open Cycles.Transport (pair)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {R:Type}[CommRing R][Algebra ℂ R]{V D:Set (Points R)}

open BoundaryAffine (map)
open BoundaryRecognition (mark iso)
open BoundaryOff (At)
open Schemes (cut actual)
variable [Algebra.FiniteType ℂ R]{A:Type}[CommRing A][Algebra ℂ A][Algebra A R][IsScalarTower ℂ A R]
    (I:Ideal R)(x:Point (affine A))

theorem fiber (h:At A R I x)(k:ℕ):
    Subsingleton (Cohomology (actual (map A R) (cut I) x) (k+2)):=by
  have :Subsingleton (Cohomology (pair (mark R I x)) (k+2)):=vanishing _ h k
  exact (backward (k+2) (iso R I x)).symm.injective.subsingleton

structure Claims:Prop where
  pair:∀{R:Type}[CommRing R][Algebra ℂ R][Algebra.FiniteType ℂ R](I:Ideal R),Off ℂ I→Higher (locus I)
  fiber:∀{R:Type}[CommRing R][Algebra ℂ R][Algebra.FiniteType ℂ R]{A:Type}[CommRing A][Algebra ℂ A]
    [Algebra A R][IsScalarTower ℂ A R](I:Ideal R)(x:Point (affine A)),
    At A R I x→∀k,Subsingleton (Cohomology (actual (map A R) (cut I) x) (k+2))
theorem verified:Claims:=⟨fun I=>vanishing I,@fiber⟩

end d67sum

end
end SharpPeriods.BoundaryVanish
