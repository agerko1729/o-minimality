module

public import PeriodPureEmbedded.Square

@[expose] public section

/-! # Closed immersions from compatible homogeneous generators -/

noncomputable section
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureEmbedded
open Schemes

open Koszul SmoothProj PureProj
variable {I R S:Type} [LinearOrder I] [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    {𝒜:ℕ→Submodule ℂ R} [GradedRing 𝒜] {ℬ:ℕ→Submodule ℂ S} [GradedRing ℬ]
    {p:I→R} {q:I→S} (g:SmoothProj.Pair.Map ℂ p q)
    (h:Proj.Standard ℂ p 𝒜) (k:Proj.Standard ℂ q ℬ) (U:Face I)

def cover (a:∀i,p i∈𝒜 1) (b:Surjective (PureNormalization.eval p)) : Scheme.OpenCover (AlgebraicGeometry.Proj 𝒜) where
  I₀:=I
  X i:=Spec (.of (patch p (basic i)))
  f i:=chartMap 𝒜 p h (basic i)
  mem₀:=by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x=>?_,fun _=>inferInstance⟩
    have e:=SmoothProj.original_cover p 𝒜 a b
    have v:x∈⨆i,AlgebraicGeometry.Proj.basicOpen 𝒜 (p i):=by rw [e];trivial
    obtain ⟨i,hi⟩:=TopologicalSpace.Opens.mem_iSup.mp v
    refine ⟨i,?_⟩
    change x∈(enter 𝒜 p h (basic i)).left.opensRange
    rw [PureProj.image,prod_basic];exact hi

theorem closed (a:∀i,p i∈𝒜 1) (b:Surjective (PureNormalization.eval p)):IsClosedImmersion (g.scheme h k):=by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P:=@IsClosedImmersion) (cover h a b)).mpr
  intro i
  change IsClosedImmersion (pullback.snd (g.scheme h k) (chartMap 𝒜 p h (basic i)))
  let u:=(fiber g h k (basic i)).flip
  have : IsClosedImmersion (specMap (g.charts (basic i))).left:=IsClosedImmersion.spec_of_surjective _ (g.surjective _)
  rw [←u.isoPullback_inv_snd]
  infer_instance

variable (a:∀i,q i∈ℬ 1) (b:Surjective (PureNormalization.eval q))
include a b in
theorem base : g.scheme h k ≫ SmoothProj.structureMap 𝒜=SmoothProj.structureMap ℬ:=by
  refine (cover k a b).hom_ext _ _ fun i=>?_
  change chartMap ℬ q k (basic i) ≫ g.scheme h k ≫ _=chartMap ℬ q k (basic i) ≫ _
  rw [←Category.assoc,square]
  exact (Over.w (specMap (g.charts (basic i)) ≫ enter 𝒜 p h (basic i))).trans (Over.w (enter ℬ q k (basic i))).symm

def map:space ℬ⟶space 𝒜:=Over.homMk (g.scheme h k) (base g h k a b)

theorem compatible : enter ℬ q k U ≫ map g h k a b=specMap (g.charts U) ≫ enter 𝒜 p h U:=
  Over.OverMorphism.ext (square g h k U)

end SharpPeriods.PureEmbedded
