module

public import PeriodHodgeSheaf.Fields

@[expose] public section

/-!
# Evaluation of germs of vector-valued sections
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.HodgeSheaf

namespace Rule

variable {X : TopCat.{0}} {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
variable (A : Rule V)

variable {U W : Opens X} {x : X}

abbrev stalk (x : X) := A.presheaf.stalk x

abbrev germ (h : x ∈ U) : A.sections U →ₗ[ℂ] A.stalk x :=
  (A.presheaf.germ U x h).hom

theorem repr (v : A.stalk x) : ∃ U : Opens X, ∃ h : x ∈ U, ∃ s : A.sections U, A.germ h s = v :=
  A.presheaf.exists_germ_eq v

theorem germ_res (h : W ≤ U) (s : A.sections U) (hx : x ∈ W) :
    A.germ hx (A.res h s) = A.germ (h hx) s :=
  A.presheaf.germ_res_apply (homOfLE h) x hx s

theorem equal_germs (hu : x ∈ U) (hw : x ∈ W) (u : A.sections U) (w : A.sections W) :
    A.germ hu u = A.germ hw w ↔ ∀ᶠ y in 𝓝 x, u.val y = w.val y := by
  constructor
  · intro h
    obtain ⟨O, ho, a, b, he⟩ := A.presheaf.germ_eq x hu hw u w h
    have e : A.res (leOfHom a) u = A.res (leOfHom b) w := he
    filter_upwards [O.2.mem_nhds ho] with y hy
    exact (A.res_eq _ u hy).symm.trans (e ▸ A.res_eq _ w hy)
  · intro e
    obtain ⟨o, h, ho, hx⟩ := mem_nhds_iff.mp (inter_mem ((U ⊓ W).2.mem_nhds ⟨hu, hw⟩) e)
    let T : Opens X := ⟨o, ho⟩
    have a : T ≤ U := fun _ hy => (h hy).1.1
    have b : T ≤ W := fun _ hy => (h hy).1.2
    apply A.presheaf.germ_ext T hx (homOfLE a) (homOfLE b)
    change A.res a u = A.res b w
    apply A.ext
    intro y hy
    rw [A.res_eq a u hy, A.res_eq b w hy]
    exact (h hy).2

def value (v : A.stalk x) : V x := (A.repr v).choose_spec.choose_spec.choose.val x

theorem value_germ (h : x ∈ U) (s : A.sections U) : A.value (A.germ h s) = s.val x :=
  ((A.equal_germs _ h _ s).mp (A.repr (A.germ h s)).choose_spec.choose_spec.choose_spec).self_of_nhds

/-- Evaluation in the fiber is well defined and linear on the
categorical stalk. -/
def evaluate (x : X) : A.stalk x →ₗ[ℂ] V x where
  toFun := A.value
  map_add' v w := by
    obtain ⟨U, hu, s, rfl⟩ := A.repr v
    obtain ⟨W, hw, t, rfl⟩ := A.repr w
    have h : x ∈ U ⊓ W := ⟨hu, hw⟩
    rw [← A.germ_res inf_le_left s h, ← A.germ_res inf_le_right t h, ← map_add,
      A.value_germ, A.value_germ, A.value_germ]
    rfl
  map_smul' c v := by
    obtain ⟨U, hu, s, rfl⟩ := A.repr v
    rw [← map_smul, A.value_germ, A.value_germ]
    rfl

end Rule

end SharpPeriods.HodgeSheaf
