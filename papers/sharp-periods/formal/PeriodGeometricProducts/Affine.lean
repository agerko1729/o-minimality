module

public import PeriodGeometricProducts.Chart

@[expose] public section

/-!
# Generic trivialization of an affine morphism together with a closed subfamily
-/

noncomputable section

open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.GeometricProducts

open RelativeBetti.Strata RelativeBetti.Geometric
open Schemes (along Point)
open scoped AffineRings
variable {S X Y : Schemes.Space} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType X.hom]
  (p : X ⟶ S) [IsAffineHom p.left] (i : Y ⟶ X) [IsClosedImmersion i.left]

theorem selectable : Selectable (Whole p i) := by
  let _ := RelativeBetti.IntegralChains.of_closed i
  refine select_pattern fun D => ?_
  obtain ⟨C,f,hm,hf⟩ := chart p D
  obtain ⟨w,hw⟩ := label_closed C i.left.isClosedEmbedding.isClosed_range
  obtain ⟨t,ht⟩ := affine f w
  refine ⟨t,fun V hV B _ _ g hg => ?_⟩
  have hD (b) : g b ∈ range D.map := by rw [D.image];exact hV.1 (hg b)
  obtain ⟨a,ha⟩ := D.reads g g.continuous hD
  let b := Classical.choice (inferInstance : Nonempty B)
  have H : Mobile (fun x : Pt C.ring => x.comp f) (Same w) ((Schemes.origin ∘ D.map) ⁻¹' V) :=
    fun T _ η hη he => ht T η hη fun x y => hV.2 _ _ (he x) (he y)
  obtain ⟨P,hP⟩ := H.parallel a (fun j => show Schemes.origin (D.map (a j)) ∈ V by rw [ha];exact hg j) b
  have he (x : Pt C.ring) (j : B) : x.comp f = a j ↔ (along p ∘ C.map) x = g j := by
    rw [comp_apply,hf,← ha,D.embedding.injective.eq_iff]
  obtain ⟨Q,hQ⟩ := parallel_congr he P hP
  have hs : Surjective (chartMap (along p) g C.map) := by
    intro z
    change z ∈ range (chartMap _ _ _)
    rw [chartMap_range]
    change z.1.2 ∈ range C.map
    rw [← hm,mem_preimage,z.2]
    exact hD _
  let e := (chartMap_embed (along p) g C.map C.embedding).isEmbedding.toHomeomorphOfSurjective hs
  refine ⟨⟨Fiber (along p ∘ C.map) (g b),{x | C.map x.1 ∈ range (along i)},Q.product.trans e,
    fun _ => rfl,?_⟩⟩
  rintro ⟨j,x⟩
  change C.map (Q.e j x).1 ∈ range (along i) ↔ C.map x.1 ∈ range (along i)
  rw [Schemes.closed_image]
  exact iff_of_eq (hw _ _ (hQ j x)).symm

end SharpPeriods.GeometricProducts
