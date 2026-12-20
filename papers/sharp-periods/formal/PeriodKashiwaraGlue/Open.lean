module

public import PeriodKashiwaraGlue.Maps

@[expose] public section

/-!
# Kashiwara's star filtration and the two open extensions
-/

noncomputable section

namespace SharpPeriods.KashiwaraGlue

open Set Function Module
open scoped Classical
set_option autoImplicit false

variable {R V E : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup E] [Module R E]



variable (N : End R V) (W M : Flag R V)

def star (j : ℤ) := (W (j+1)).map N ⊔ M j ⊓ W j
abbrev openStar := glue N LinearMap.id W (shift M 2)
abbrev openShriek := glue LinearMap.id N W M

namespace Relative
variable {N W M} (h : Relative N W M)
include h

theorem starData : Data N LinearMap.id W M (KashiwaraGlue.shift M 2) :=
  ⟨h,h.relative.shift 2,h.move,fun _ _ a => a⟩

theorem shriekData : Data LinearMap.id N W M M :=
  ⟨h,h.relative,fun _ _ a => a,h.move⟩

theorem open_formula (j : ℤ) : openStar N W M j=star N W M (j-2) := by
  rw [openStar,h.starData.sharper,star,show j-2+1=j-1 by omega]
  rfl

theorem shriek_formula (j : ℤ) : openShriek N W M j=W (j-1) ⊔ M j ⊓ (W (j-2)).comap N := by
  rw [openShriek,h.shriekData.sharper,Submodule.map_id]

theorem star_relative : Relative N (star N W M) M := by
  have a := h.starData.relative.shift (-2)
  have t : KashiwaraGlue.shift (openStar N W M) (-2)=star N W M := by
    funext k
    rw [KashiwaraGlue.shift,h.open_formula,sub_neg_eq_add,add_sub_cancel_right]
  have j : KashiwaraGlue.shift (KashiwaraGlue.shift M 2) (-2)=M := by
    funext k
    rw [KashiwaraGlue.shift,KashiwaraGlue.shift,sub_neg_eq_add,add_sub_cancel_right]
  rw [j] at a
  rw [← t]
  exact a

theorem shriek_relative : Relative N (openShriek N W M) M := h.shriekData.relative
end Relative


end SharpPeriods.KashiwaraGlue
