module

public import PeriodTransverseBetti.Constant

@[expose] public section

/-!
# Computing section cohomology on an open subspace
-/

namespace SharpPeriods.TransverseBetti

open Set Function Filter Metric Topology SharpLN.LN AlgebraicBundle

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Mod Psh)
open scoped Classical

open DerivedImage
attribute [local instance] HasDerivedCategory.standard
variable {X Y : TopCat.{0}}
open TopCat.Sheaf (IsFlasque)
variable (U : Opens X)
abbrev block := TopCat.of U
abbrev sub : block U ⟶ X := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
theorem opens : IsOpenEmbedding (sub U) := U.2.isOpenEmbedding_subtypeVal
abbrev incl := (opens U).functor
abbrev trim := (opens U).sheafPullback Mod
instance : (trim U).Additive where
  map_add := rfl
instance : PreservesFiniteLimits (trim U) := preservesFiniteLimits_of_natIso ((opens U).sheafPullbackIso Mod)
instance : PreservesFiniteColimits (trim U) := preservesFiniteColimits_of_natIso ((opens U).sheafPullbackIso Mod)

theorem to_top : (incl U).obj ⊤ = U := by
  ext x
  exact ⟨fun ⟨y,_,eq⟩ => eq ▸ y.2,fun hx => ⟨⟨x,hx⟩,trivial,rfl⟩⟩

theorem trim_flasque (A : Sh X) [IsFlasque A] : IsFlasque ((trim U).obj A) where
  epi i := TopCat.Presheaf.IsFlasque.epi (F := A.obj) ((incl U).op.map i)

abbrev cut := (trim U).mapHomologicalComplex (.up ℕ)

variable (A : Sh X) (K : CochainComplex (Sh X) ℕ) (u : (atNatZero X).obj A ⟶ K)
  (hu : QuasiIso u) (hs : ∀ n,IsFlasque (K.X n))

def cutIso : (evaluated U).obj K ≅ (evaluated ⊤).obj ((cut U).obj K) := by
  let e := eqToIso (congrArg (fun V => (evaluated V).obj K) (to_top U).symm)
  exact e ≪≫ HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by intros;exact (Category.id_comp _).trans (Category.comp_id _).symm)

def openIso (n : ℕ) : ((evaluated U).obj K).homology n ≅ (H (block U) n).obj ((trim U).obj A) := by
  let e := ((HomologicalComplex.singleMapHomologicalComplex (trim U) (.up ℕ) 0).app A).symm
  let a := e.hom ≫ (cut U).map u
  have h : QuasiIso a := quasiIso_comp _ _ (hφ := RelativeBetti.Image.iso_quasi e)
    (hφ' := RelativeBetti.Image.exact_quasi (trim U) u hu)
  have t (j : ℕ) : IsFlasque (((cut U).obj K).X j) := by
    have := hs j
    exact trim_flasque U (K.X j)
  exact (HomologicalComplex.homologyFunctor Mod (.up ℕ) n).mapIso (cutIso U K) ≪≫
    globalIso ((trim U).obj A) _ a h t n

end
end SharpPeriods.TransverseBetti
