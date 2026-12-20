module

public import PeriodProj.Naturality
public import PeriodSmoothProjective.Geometry
public import PeriodSchemes

@[expose] public section

/-! # Affine ratio rings and their actual open immersions into a standard projective scheme -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureProj
open Koszul SmoothProj Schemes
variable {ι R : Type} [LinearOrder ι] [CommRing R] [Algebra ℂ R]
  (𝒜 : ℕ → Submodule ℂ R) [GradedRing 𝒜] (p : ι → R)
  (h : SharpPeriods.Proj.Standard ℂ p 𝒜) (S : Face ι)

abbrev space := Over.mk (SmoothProj.structureMap 𝒜)
abbrev patch := ↥(Proj.chart ℂ p S)
abbrev identify := Proj.equivalence ℂ p 𝒜 h S

/-- The spectrum of the affine ratio ring maps onto exactly
the corresponding homogeneous basic open. -/
def chartMap : Spec (.of (patch p S)) ⟶ AlgebraicGeometry.Proj 𝒜 :=
  Spec.map (CommRingCat.ofHom (identify 𝒜 p h S).toRingHom) ≫
    AlgebraicGeometry.Proj.awayι 𝒜 _ (Proj.prod_degree ℂ p 𝒜 h S)
      (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr S.prop))

def enter : Schemes.affine (patch p S) ⟶ space 𝒜 := Over.homMk (chartMap 𝒜 p h S) (by
  change chartMap 𝒜 p h S ≫ SmoothProj.structureMap 𝒜 = Spec.map _
  simp only [chartMap,SmoothProj.structureMap,Category.assoc,AlgebraicGeometry.Proj.awayι_toSpecZero_assoc,←Spec.map_comp]
  congr 1)

instance openedChart : IsOpenImmersion (chartMap 𝒜 p h S) := by
  have := isIso_of_equiv (identify 𝒜 p h S)
  unfold chartMap
  infer_instance

instance opened : IsOpenImmersion (enter 𝒜 p h S).left := openedChart 𝒜 p h S

theorem image : (enter 𝒜 p h S).left.opensRange = AlgebraicGeometry.Proj.basicOpen 𝒜 (prodAt p S.val) := by
  have := isIso_of_equiv (identify 𝒜 p h S)
  change (chartMap 𝒜 p h S).opensRange = _
  unfold chartMap
  rw [Scheme.Hom.opensRange_comp_of_isIso,AlgebraicGeometry.Proj.opensRange_awayι]

theorem restriction {T : Face ι} (g : S ≤ T) :
    specMap (Proj.res ℂ p g) ≫ enter 𝒜 p h S = enter 𝒜 p h T := by
  have he : CommRingCat.ofHom (identify 𝒜 p h S).toRingHom ≫ CommRingCat.ofHom (Proj.res ℂ p g).toRingHom =
      CommRingCat.ofHom (Proj.restriction ℂ p 𝒜 h g) ≫ CommRingCat.ofHom (identify 𝒜 p h T).toRingHom := by
    apply CommRingCat.hom_ext
    ext x : 1
    exact (Proj.natural ℂ p 𝒜 h g x).symm
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (Proj.res ℂ p g).toRingHom) ≫ chartMap 𝒜 p h S = chartMap 𝒜 p h T
  unfold chartMap
  rw [←Category.assoc,←Spec.map_comp,he,Spec.map_comp,Category.assoc,Proj.restriction,
    AlgebraicGeometry.Proj.SpecMap_awayMap_awayι]
  rfl

end SharpPeriods.PureProj
