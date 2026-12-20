module

public import PeriodRelativeBettiImage.Assembly

@[expose] public section

/-!
# Flasqueness of the sheafified relative singular cochains
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set CategoryTheory TopCat.Presheaf TopologicalSpace Opposite

variable {X : TopCat.{0}} (Z : Set X)

/-- This assertion is local to the given open even if the ambient
space is non-Hausdorff. -/
theorem regular_onto (n : ℕ) (U : Opens X) [RegularSpace U] (hl : IsLindelof (U : Set X)) :
    Function.Surjective (toLocal (raw Z n) U) := by
  intro a
  by_cases h : (U : Set X).Nonempty
  · obtain ⟨p,hp⟩ := patches a hl h
    exact assemble p hp
  · exact ⟨0,section_ext ((resolved Z).X n) _ _ _ (fun x hx => False.elim (h ⟨x,hx⟩))⟩

variable [RegularSpace X] [HereditarilyLindelofSpace X]

theorem sections_onto (n : ℕ) (U : Opens X) : Function.Surjective (toLocal (raw Z n) U) :=
  regular_onto Z n U (HereditarilyLindelofSpace.isLindelof _)

/-- Restriction along every inclusion of opens is surjective. -/
instance flasque (n : ℕ) : TopCat.Sheaf.IsFlasque ((resolved Z).X n) where
  epi {U V} i := by
    refine (ModuleCat.epi_iff_surjective _).mpr fun a => ?_
    obtain ⟨b,hb⟩ := sections_onto Z n V.unop a
    obtain ⟨c,hc⟩ := res_onto Z (leOfHom i.unop) n b
    exact ⟨toLocal (raw Z n) U.unop c,((cut_local _ _ _).symm.trans
      (congrArg (toLocal (raw Z n) V.unop) hc)).trans hb⟩

end SharpPeriods.RelativeBetti.Image
