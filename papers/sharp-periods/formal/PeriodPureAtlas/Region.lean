module

public import PeriodPureAtlas.Absolute

@[expose] public section

/-! # Identification of an unmarked affine region by its universal property -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureAtlas
open Schemes

open PureSpan
variable {X Y : Space} {R L : Type} [CommRing R] [Algebra ℂ R] [CommRing L] [Algebra ℂ L]

variable {b : Y ⟶ X} {W : X.left.Opens} {r : Prop} (A : Region b W r)
  (j : affine R ⟶ X) [IsOpenImmersion j.left] (z : ¬r) (e : range j.left = W)

include z e in
theorem region_iso : ∃ g : affine R ≅ affine (A.ring : Type),g.hom ≫ A.into = j := by
  obtain ⟨f,hf⟩ := A.universal _ j e.subset (fun h => (z h).elim)
  let v := IsOpenImmersion.lift j.left A.into.left (A.inside.trans e.superset)
  have hv : v ≫ j.left = A.into.left := IsOpenImmersion.lift_fac ..
  let a : affine (A.ring : Type) ⟶ affine R := Over.homMk v (by
    rw [←j.w,←Category.assoc,hv,A.into.w])
  have ha : a ≫ j = A.into := Over.OverMorphism.ext hv
  have mono {B C D : Space} (g : B ⟶ C) [Mono g.left] (u v : D ⟶ B) (h : u ≫ g = v ≫ g) : u = v :=
    Over.OverMorphism.ext ((cancel_mono g.left).mp (congrArg Over.Hom.left h))
  refine ⟨⟨f,a,mono j _ _ ?_,mono A.into _ _ ?_⟩,hf⟩
  · rw [Category.assoc,ha,hf,Category.id_comp]
  rw [Category.assoc,hf,ha,Category.id_comp]

def algebra (g : affine R ≅ affine L) : L ≃ₐ[ℂ] R :=
  AlgEquiv.ofAlgHom (algebraMapOf g.hom) (algebraMapOf g.inv)
    (spec_inj (by rw [spec_comp,spec_recover,spec_recover,g.hom_inv_id,spec_id]))
    (spec_inj (by rw [spec_comp,spec_recover,spec_recover,g.inv_hom_id,spec_id]))

def coordinates : (A.ring : Type) ≃ₐ[ℂ] R := algebra (region_iso A j z e).choose

theorem coordinates_eq : specMap (coordinates A j z e).toAlgHom ≫ A.into = j := by
  change specMap (algebraMapOf (region_iso A j z e).choose.hom) ≫ _ = _
  rw [spec_recover,(region_iso A j z e).choose_spec]

end SharpPeriods.PureAtlas
