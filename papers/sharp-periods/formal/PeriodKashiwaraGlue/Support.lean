module

public import PeriodKashiwaraGlue.Gluing

@[expose] public section

/-!
# Direct decomposition into the strict-support image and punctual kernel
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

omit h in
theorem image (k : ℤ) {v : V} (a : v∈W (k-1)) : f v∈glue f g W P k :=
  Submodule.mem_sup_left ⟨v,a,rfl⟩

omit h in
theorem central (k : ℤ) {v : E} (a : v∈P k) (b : g v∈W (k-1)) : v∈glue f g W P k :=
  Submodule.mem_sup_right ⟨a,b⟩

theorem direct (k : ℤ) : (W (k-1)).map f ⊓ (W (k-2)).comap g ≤ glue f g W P (k-1) := by
  rintro _ ⟨⟨v,u,rfl⟩,b⟩
  have t : ((g.comp f)^1) v∈W (k-1-1) ⊔ M (k-1-2*↑(1:ℕ)) := by
    rw [pow_one,show k-1-1=k-2 by omega]
    exact Submodule.mem_sup_left b
  have q := h.nearby.reflect (k-1) 1 (k-1) (by omega) u t
  obtain ⟨x,hx,y,hy,vxy⟩ := Submodule.mem_sup.mp q
  have z : g (f y)∈W (k-1-1) := by
    have w : g (f v)∈W (k-1-1) := by rwa [show k-1-1=k-2 by omega]
    rw [← vxy,map_add,map_add] at w
    simpa using (W _).sub_mem w (h.nearby.stable _ hx)
  rw [← vxy,map_add]
  exact Submodule.add_mem _ (image _ hx) (central _ (h.can _ hy) z)

theorem support : Support f g W (glue f g W P) := by
  refine ⟨fun k _ a => image k a,h.inside,?_,h.direct⟩
  intro k
  conv_lhs => rw [h.sharper k]
  exact sup_le_sup_left (le_inf ((h.sharper k).ge.trans' le_sup_right) inf_le_right) _

theorem point (k : ℤ) : glue f g W P k ⊓ (W (k-2)).comap g =
    glue f g W P (k-1) ⊔ supported g W P k := by
  apply le_antisymm
  · rw [h.sharper k,sup_comm, sup_inf_assoc_of_le _ (inf_le_right : supported g W P k≤_),sup_comm]
    exact sup_le_sup_right (h.direct k) _
  refine sup_le (le_inf (h.bounded.mono (by omega)) ?_) (le_inf ?_ inf_le_right)
  · rw [show k-2=k-1-1 by omega]
    exact h.inside (k-1)
  rw [h.sharper]
  exact le_sup_right

omit h in
theorem punctual (k : ℤ) {v : E} (u : v∈P (k-1)) (w : g v∈W (k-2)) : v∈glue f g W P (k-1) :=
  central _ u (by rwa [show k-1-1=k-2 by omega])
end Data


end SharpPeriods.KashiwaraGlue
