module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

@[expose] public section

/-!
# Left exact functors on sheaves of complex vector spaces
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.DerivedImage

variable {X Y : TopCat.{0}}

abbrev Sh (X : TopCat.{0}) := TopCat.Sheaf (ModuleCat.{0} ℂ) X
abbrev push (f : X ⟶ Y) := TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) f

instance (f : X ⟶ Y) : (push f).Additive := ⟨rfl⟩

abbrev groups (X : TopCat.{0}) : Sh X ⥤ TopCat.Sheaf AddCommGrpCat.{0} X :=
  sheafCompose _ (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})

instance (X : TopCat.{0}) : (groups X).Additive := ⟨rfl⟩

instance (X : TopCat.{0}) : PreservesFiniteLimits (groups X) := by
  let J := WalkingParallelPair
  let W := (Functor.whiskeringRight (Opens X)ᵒᵖ _ _).obj (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})
  let M := TopCat.Sheaf.forget (ModuleCat.{0} ℂ) X
  let A := TopCat.Sheaf.forget AddCommGrpCat.{0} X
  have : PreservesLimitsOfShape J W := inferInstance
  have : PreservesLimitsOfShape J M := inferInstance
  have : PreservesLimitsOfShape J (groups X ⋙ A) :=
    inferInstanceAs (PreservesLimitsOfShape J (M ⋙ W))
  have : PreservesLimitsOfShape J (groups X) := preservesLimitsOfShape_of_reflects_of_preserves _ A
  apply ((groups X).preservesFiniteLimits_tfae.out 3 4 rfl rfl).mp
  intro _ _ _
  infer_instance

variable {D : Type*} [Category* D] [Abelian D] {S : ShortComplex (Sh X)}

/-- A left exact functor preserves a short exact sequence as
soon as the last map stays epic. -/
theorem short_map (h : S.ShortExact) (F : Sh X ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    (e : Epi (F.map S.g)) : (S.map F).ShortExact := by
  have t := (F.preservesFiniteLimits_iff_forall_exact_map_and_mono.mp inferInstance) S h
  exact ShortComplex.ShortExact.mk' t.1 t.2 e

theorem epi_of_apps {A B : Sh X} (p : A ⟶ B) (h : ∀ U, Epi (p.hom.app U)) : Epi p := by
  have := h
  exact (TopCat.Sheaf.forget _ X).epi_of_epi_map (NatTrans.epi_of_epi_app p.hom)

end SharpPeriods.DerivedImage
