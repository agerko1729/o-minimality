module

public import PeriodHodgeSheaf.System
public import PeriodHodgeSheaf.Gluing

@[expose] public section

/-!
# The field of stalks of a sheaf of vector spaces
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.HodgeSheaf

namespace Stalks

variable {X : TopCat.{0}} (B : TopCat.Sheaf (ModuleCat.{0} ℂ) X)
variable {U W : Opens X} {x : X}

abbrev fiber (x : X) := B.presheaf.stalk x

def field (s : B.presheaf.obj (op U)) (y : X) : fiber B y :=
  if hy : y ∈ U then (B.presheaf.germ U y hy).hom s else 0

theorem field_eq (s : B.presheaf.obj (op U)) (hx : x ∈ U) :
    field B s x = (B.presheaf.germ U x hx).hom s := dite_eq_left hx

theorem res (i : W ⟶ U) (s : B.presheaf.obj (op U)) (hx : x ∈ W) :
    field B ((B.presheaf.map i.op).hom s) x = field B s x := by
  rw [field_eq _ _ hx, field_eq _ _ (leOfHom i hx)]
  exact B.presheaf.germ_res_apply i x hx s

/-- A local section of the space of germs. -/
def represented (x : X) (s : ∀ y, fiber B y) : Prop :=
  ∃ U : Opens X, x ∈ U ∧ ∃ u : B.presheaf.obj (op U), ∀ᶠ y in 𝓝 x, field B u y = s y

theorem add {s t} (hs : represented B x s) (ht : represented B x t) :
    represented B x (s+t) := by
  obtain ⟨U, hu, u, he⟩ := hs
  obtain ⟨W, hw, w, hf⟩ := ht
  let a : U ⊓ W ⟶ U := homOfLE inf_le_left
  let b : U ⊓ W ⟶ W := homOfLE inf_le_right
  have h : x ∈ U ⊓ W := ⟨hu, hw⟩
  refine ⟨U ⊓ W, h, (B.presheaf.map a.op).hom u + (B.presheaf.map b.op).hom w, ?_⟩
  filter_upwards [(U ⊓ W).2.mem_nhds h, he, hf] with y hy ey fy
  rw [field_eq _ _ hy, map_add, ← field_eq _ _ hy, ← field_eq _ _ hy,
    res _ a u hy, res _ b w hy, ey, fy]
  rfl

def rule : Rule (fun x => ↑(fiber B x)) where
  atPoint x := {
    carrier := {s | represented B x s}
    zero_mem' := ⟨⊤, trivial, 0, .of_forall (fun y => (field_eq B _ (show y ∈ ⊤ from trivial)).trans (map_zero _))⟩
    add_mem' := add B
    smul_mem' c s hs := by
      obtain ⟨U, hx, u, hu⟩ := hs
      refine ⟨U, hx, c • u, ?_⟩
      filter_upwards [U.2.mem_nhds hx, hu] with y hy e
      rw [field_eq _ _ hy, map_smul, ← field_eq _ _ hy, e]
      rfl }
  congr h e := by
    obtain ⟨U, hx, u, hu⟩ := h
    exact ⟨U, hx, u, (hu.and e).mono fun _ hy => hy.1.trans hy.2⟩

end Stalks

end SharpPeriods.HodgeSheaf
