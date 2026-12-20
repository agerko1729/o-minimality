module

public import PeriodKashiwaraGlue.Support

@[expose] public section

/-!
# Reflection on the vanishing-cycle weights
-/

noncomputable section

namespace SharpPeriods.KashiwaraGlue

open Set Function Module
open scoped Classical
set_option autoImplicit false

variable {R V E : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup E] [Module R E]


variable {f : V →ₗ[R] E} {g : E →ₗ[R] V} {W M : Flag R V} {P : Flag R E}
namespace Data
variable (h : Data f g W M P)
include h

theorem through_lower (k j : ℤ) {y : E} (a : y∈glue f g W P k ⊔ P j) :
    g y∈W (k-1) ⊔ M (j-2) := by
  obtain ⟨v,u,w,t,rfl⟩ := Submodule.mem_sup.mp a
  rw [map_add]
  exact Submodule.add_mem_sup (h.inside k u) (h.var j t)

theorem lift_lower (k j : ℤ) {y : V} (a : y∈W (k-1) ⊔ M j) :
    f y∈glue f g W P k ⊔ P j := by
  obtain ⟨v,u,w,t,rfl⟩ := Submodule.mem_sup.mp a
  rw [map_add]
  exact Submodule.add_mem_sup (image k u) (h.can j t)

theorem injective (k : ℤ) (j : ℕ) (v : E) (x : v∈glue f g W P k⊓P (k+j))
    (a : ((f.comp g)^j) v∈glue f g W P (k-1) ⊔ P (k-j-1)) :
    v∈glue f g W P (k-1) ⊔ P (k+j-1) := by
  by_cases u : j=0
  · simpa [u] using a
  have w := h.through_lower _ _ a
  rw [through] at w
  have b := x.1
  rw [h.sharper] at b
  obtain ⟨_,⟨y,hy,rfl⟩,z,hz,e⟩ := Submodule.mem_sup.mp b
  rw [← e,map_add,map_add] at w
  have p : ((g.comp f)^j) (g z)∈W (k-1-1) := by
    rw [show k-1-1=k-2 by omega]
    exact stable_power (h.nearby.stable _) j hz.2
  have q : ((g.comp f)^(j+1)) y∈W (k-1-1) ⊔ M (k+j-1-2*↑(j+1)) := by
    rw [pow_succ,End.mul_apply,LinearMap.comp_apply,show k+j-1-2*↑(j+1)=k-j-1-2 by omega]
    simpa using Submodule.sub_mem _ w (Submodule.mem_sup_left p)
  have t := h.nearby.reflect (k-1) (j+1) (k+j-1) (by omega) hy q
  rw [← e]
  exact Submodule.add_mem _ (h.lift_lower _ _ t) (Submodule.mem_sup_right (h.vanishing.mono (by omega) hz.1))
end Data


end SharpPeriods.KashiwaraGlue
