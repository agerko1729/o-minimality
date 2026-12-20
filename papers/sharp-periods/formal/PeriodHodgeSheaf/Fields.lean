module

public import PeriodHodgeSystem.Germs
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

@[expose] public section

/-!
# Local linear conditions on fields of complex vector spaces
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.HodgeSheaf

variable {X : TopCat.{0}} {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]

/-- A linear condition on local fields which depends only on
their germs. -/
structure Rule {X : TopCat.{0}} (V : X → Type) [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] where
  atPoint : Hodge.Germs V
  congr : ∀ {x s t}, s ∈ atPoint x → (∀ᶠ y in 𝓝 x, s y = t y) → t ∈ atPoint x

namespace Rule

variable (A : Rule V) (U : Opens X)

/-- Sections are represented by functions extended by zero. -/
def sections : Submodule ℂ (∀ x, V x) where
  carrier := {s | (∀ x ∈ U, s ∈ A.atPoint x) ∧ ∀ x ∉ U, s x = 0}
  zero_mem' := ⟨fun x _ => (A.atPoint x).zero_mem, fun _ _ => rfl⟩
  add_mem' ha hb := ⟨fun x hx => (A.atPoint x).add_mem (ha.1 x hx) (hb.1 x hx),
    fun x hx => by simp only [Pi.add_apply, ha.2 x hx, hb.2 x hx, add_zero]⟩
  smul_mem' t _ ha := ⟨fun x hx => (A.atPoint x).smul_mem t (ha.1 x hx),
    fun x hx => by simp only [Pi.smul_apply, ha.2 x hx, smul_zero]⟩

def cut : (∀ x, V x) →ₗ[ℂ] (∀ x, V x) where
  toFun f x := if x ∈ U then f x else 0
  map_add' _ _ := funext fun x => by by_cases h : x ∈ U <;> simp [h]
  map_smul' _ _ := funext fun x => by by_cases h : x ∈ U <;> simp [h]

theorem cut_eq {x} (hx : x ∈ U) (s : ∀ x, V x) : cut U s x = s x := ite_eq_left hx

theorem cut_near {x} (hx : x ∈ U) (s : ∀ x, V x) : ∀ᶠ y in 𝓝 x, cut U s y = s y :=
  Filter.mem_of_superset (U.2.mem_nhds hx) fun _ hy => cut_eq U hy s

theorem cut_mem {s : ∀ x, V x} (hs : ∀ x ∈ U, s ∈ A.atPoint x) : cut U s ∈ A.sections U :=
  ⟨fun x hx => A.congr (hs x hx) ((cut_near U hx s).mono fun _ h => h.symm),
    fun _ h => ite_eq_right h⟩

variable {U}

theorem ext {s t : A.sections U} (h : ∀ x ∈ U, s.val x = t.val x) : s = t := by
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ U
  · exact h x hx
  · rw [s.property.2 _ hx, t.property.2 _ hx]

def res {W : Opens X} (h : W ≤ U) : A.sections U →ₗ[ℂ] A.sections W :=
  (cut W).restrict fun _ hs => A.cut_mem W fun x hx => hs.1 x (h hx)

theorem res_eq {W : Opens X} (h : W ≤ U) (s : A.sections U) {x} (hx : x ∈ W) :
    (A.res h s).val x = s.val x := cut_eq W hx _

def presheaf : TopCat.Presheaf (ModuleCat.{0} ℂ) X where
  obj O := ModuleCat.of ℂ (A.sections O.unop)
  map f := ModuleCat.ofHom (A.res (leOfHom f.unop))
  map_id O := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    exact A.ext (fun _ hx => A.res_eq le_rfl s hx)
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply A.ext
    intro x hx
    have a := leOfHom f.unop
    have b := leOfHom g.unop
    change (A.res (b.trans a) s).val x = (A.res b (A.res a s)).val x
    rw [A.res_eq _ _ hx, A.res_eq _ _ hx, A.res_eq _ _ (b hx)]

end Rule

end SharpPeriods.HodgeSheaf
