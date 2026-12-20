module

public import PeriodRelativeBettiBaseChange.Stalk

@[expose] public section

/-!
# Exactness of the analytic inverse image on sheaves of rational vector spaces
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Rational (ModQ Sh Psh)

namespace Transfer

variable {X Y : TopCat.{0}} (f : X ⟶ Y)

instance : (back f).Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (back f)
  exact (back f).additive_of_preservesBinaryBiproducts

instance : (back f).PreservesMonomorphisms where
  preserves a _ := by
    apply (TopCat.Presheaf.mono_iff_stalk_mono ((back f).map a)).mpr
    intro x
    let I := source f x
    have hm : Mono ((atPoint (f x)).map a) :=
      (TopCat.Presheaf.mono_iff_stalk_mono a).mp inferInstance _
    have he := source_natural f x a
    have e := (Iso.eq_inv_comp (I _)).mpr he.symm
    change Mono ((atPoint x).map ((back f).map a))
    rw [e]
    infer_instance

instance : PreservesFiniteLimits (back f) := by
  let F := back f
  have : F.PreservesHomology := by
    simp only [F.exact_tfae.out 3 1]
    intro S h
    have hh := (F.preservesFiniteColimits_tfae.out 4 1).mp (inferInstance : PreservesFiniteColimits F)
    refine ShortComplex.ShortExact.mk' (hh S h).left ?_ (hh S h).right
    have := h.2
    exact F.map_mono _
  exact F.preservesFiniteLimits_of_preservesHomology

end Transfer

end SharpPeriods.RelativeBetti.BaseChange
