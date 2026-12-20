module

public import PeriodDerivedImage.Sheaves
public import Mathlib.Topology.Sheaves.LocallySurjective

@[expose] public section

/-!
# Flasque kernels and exact direct images
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.DerivedImage

variable {X Y : TopCat.{0}}

open TopCat.Sheaf (IsFlasque)
variable {A B : Sh X}

theorem groups_epi (p : A ⟶ B) [Epi p] : Epi ((groups X).map p) := by
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  exact (TopCat.Presheaf.isLocallySurjective_iff p.hom).mp
    ((TopCat.Sheaf.isLocallySurjective_iff_epi p).mpr inferInstance)

theorem groups_flasque (A : Sh X) [IsFlasque A] : IsFlasque ((groups X).obj A) where
  epi i := (AddCommGrpCat.epi_iff_surjective _).2 ((ModuleCat.epi_iff_surjective (A.obj.map i)).1 inferInstance)

variable {S : ShortComplex (Sh X)} (h : S.ShortExact)

include h in
theorem groups_short : (S.map (groups X)).ShortExact := by
  have := h.epi_g
  exact short_map h (groups X) (groups_epi S.g)

variable [IsFlasque S.X₁]

include h in
theorem apps_epi (U : Opens X) : Epi (S.g.hom.app (op U)) := by
  have : IsFlasque (S.map (groups X)).X₁ := groups_flasque S.X₁
  have t := TopCat.Sheaf.IsFlasque.epi_of_shortExact (U := U) (groups_short h)
  exact (ModuleCat.epi_iff_surjective _).mpr ((AddCommGrpCat.epi_iff_surjective _).mp t)

include h in
theorem quotient_flasque [IsFlasque S.X₂] : IsFlasque S.X₃ where
  epi {U V} i := by
    have : Epi (S.g.hom.app V) := apps_epi h V.unop
    have : Epi (S.X₂.obj.map i) := TopCat.Presheaf.IsFlasque.epi i
    exact epi_of_epi_fac (S.g.hom.naturality i).symm

include h in
theorem push_short (f : X ⟶ Y) : (S.map (push f)).ShortExact := by
  refine short_map h _ (epi_of_apps _ fun U => ?_)
  exact apps_epi h ((Opens.map f).obj U.unop)

end SharpPeriods.DerivedImage
