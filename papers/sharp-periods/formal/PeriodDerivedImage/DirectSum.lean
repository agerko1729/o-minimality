module

public import PeriodDerivedImage.Injective

@[expose] public section

/-!
# Flasqueness of direct sums and zero objects
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.DerivedImage

variable {X Y : TopCat.{0}}

open TopCat.Sheaf (IsFlasque)
variable {A B T : Sh X}

theorem zero_flasque (h : IsZero A) : IsFlasque A := by
  have := h.injective
  exact injective_flasque _

/-- The total identity is sufficient, even for a direct summand
of a sum of flasque sheaves. -/
theorem of_total [IsFlasque A] [IsFlasque B] (a : T ⟶ A) (b : T ⟶ B) (p : A ⟶ T) (q : B ⟶ T)
    (e : a ≫ p + b ≫ q = 𝟙 T) : IsFlasque T where
  epi {U V} i := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro v
    obtain ⟨s, hs⟩ := (ModuleCat.epi_iff_surjective (A.obj.map i)).mp inferInstance ((a.hom.app V).hom v)
    obtain ⟨t, ht⟩ := (ModuleCat.epi_iff_surjective (B.obj.map i)).mp inferInstance ((b.hom.app V).hom v)
    refine ⟨(p.hom.app U).hom s + (q.hom.app U).hom t, ?_⟩
    have ep : (T.obj.map i).hom ((p.hom.app U).hom s) = (p.hom.app V).hom ((a.hom.app V).hom v) :=
      (ConcreteCategory.congr_hom (p.hom.naturality i).symm s).trans (congrArg (p.hom.app V).hom hs)
    have eq : (T.obj.map i).hom ((q.hom.app U).hom t) = (q.hom.app V).hom ((b.hom.app V).hom v) :=
      (ConcreteCategory.congr_hom (q.hom.naturality i).symm t).trans (congrArg (q.hom.app V).hom ht)
    exact ((map_add (T.obj.map i).hom _ _).trans (congrArg₂ (· + ·) ep eq)).trans
      (ConcreteCategory.congr_hom (congrArg (fun φ : T ⟶ T => φ.hom.app V) e) v)

end SharpPeriods.DerivedImage
