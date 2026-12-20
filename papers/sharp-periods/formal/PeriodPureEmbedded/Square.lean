module

public import PeriodPureProjection
public import PeriodClosedProjective.Pullback
public import PeriodProjectivePair.Scheme
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

@[expose] public section

/-! # Pullback squares for the chart maps on standard graded Proj -/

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

abbrev away:=g.awayMap h k (g.prod U)

theorem natural (x:Proj.Homogeneous ℂ p 𝒜 U) :
    g.charts U (identify 𝒜 p h U x)=identify ℬ q k U (away g h k U x):=by
  apply Subtype.ext
  change g.ambient U x.val=(away g h k U x).val
  obtain ⟨i,v,hv,rfl⟩:=HomogeneousLocalization.Away.mk_surjective 𝒜 (Proj.prod_degree _ _ _ h U) x
  rw [away,g.fraction h k (g.prod U) (Proj.prod_degree _ _ _ h U) (Proj.prod_degree _ _ _ k U)]
  apply (IsLocalization.Away.algebraMap_pow_isUnit (prodAt q U.val) i (S:=Proj.Loc q U)).mul_left_cancel
  have e:=congrArg (g.ambient U) (Proj.fraction_eq ℂ p 𝒜 h U i v hv)
  rw [map_mul,map_pow,g.value_incl,g.value_incl,g.prod] at e
  exact e.trans (Proj.fraction_eq ℂ q ℬ k U i _ ((g.graded h k).map_mem hv)).symm

theorem square : chartMap ℬ q k U ≫ g.scheme h k = (specMap (g.charts U)).left ≫ chartMap 𝒜 p h U:=by
  have e: CommRingCat.ofHom (identify 𝒜 p h U).toRingHom ≫ CommRingCat.ofHom (g.charts U).toRingHom=
      CommRingCat.ofHom (away g h k U) ≫ CommRingCat.ofHom (identify ℬ q k U).toRingHom:=by
    apply CommRingCat.hom_ext
    ext x:1
    exact natural g h k U x
  change _=Spec.map (CommRingCat.ofHom (g.charts U).toRingHom) ≫ _
  symm
  rw [chartMap,←Category.assoc,←Spec.map_comp,e,Spec.map_comp,Category.assoc,away,←g.map_away,
    chartMap,Category.assoc]

theorem image : g.scheme h k ⁻¹ᵁ (chartMap 𝒜 p h U).opensRange=(chartMap ℬ q k U).opensRange:=by
  have a:(chartMap 𝒜 p h U).opensRange=AlgebraicGeometry.Proj.basicOpen 𝒜 (prodAt p U.val):=PureProj.image ..
  have b:(chartMap ℬ q k U).opensRange=AlgebraicGeometry.Proj.basicOpen ℬ (prodAt q U.val):=PureProj.image ..
  rw [a,b,Pair.Map.scheme,AlgebraicGeometry.Proj.map_preimage_basicOpen]
  exact congrArg _ (g.prod U)

theorem fiber : IsPullback (specMap (g.charts U)).left (chartMap ℬ q k U) (chartMap 𝒜 p h U) (g.scheme h k):=
  IsOpenImmersion.isPullback _ _ _ _ (square ..) (image ..)

end SharpPeriods.PureEmbedded
