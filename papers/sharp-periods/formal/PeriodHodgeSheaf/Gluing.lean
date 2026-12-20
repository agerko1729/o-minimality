module

public import PeriodHodgeSheaf.Fields
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

@[expose] public section

/-!
# Gluing fields with a germ-local linear condition
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.HodgeSheaf

namespace Rule

variable {X : TopCat.{0}} {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
variable (A : Rule V)

private theorem patch {ι : Type} (U : ι → Opens X) (s : ∀ i, A.sections (U i))
    (h : ∀ i j x, x ∈ U i → x ∈ U j → (s i).val x = (s j).val x) :
    ∃ a : A.sections (iSup U), ∀ i x, x ∈ U i → a.val x = (s i).val x := by
  let g := fun x => if e : ∃ i, x ∈ U i then (s e.choose).val x else 0
  have he (i x) (hx : x ∈ U i) : g x = (s i).val x := by
    have k : ∃ j, x ∈ U j := ⟨i, hx⟩
    dsimp only [g]
    rw [dite_eq_left k]
    exact h _ _ _ k.choose_spec hx
  have hg : g ∈ A.sections (iSup U) := by
    constructor
    · intro x hx
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
      apply A.congr ((s i).property.1 x hi)
      exact Filter.mem_of_superset ((U i).2.mem_nhds hi) (fun y hy => (he i y hy).symm)
    · intro x hx
      exact dite_eq_right (fun k => hx (Opens.mem_iSup.mpr k))
  exact ⟨⟨g, hg⟩, he⟩

theorem isSheaf : A.presheaf.IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι U s h
  let t : ∀ i, A.sections (U i) := s
  have he (i j x) (hi : x ∈ U i) (hj : x ∈ U j) : (t i).val x = (t j).val x := by
    have hx : x ∈ U i ⊓ U j := ⟨hi, hj⟩
    have e : A.res (inf_le_left : U i ⊓ U j ≤ U i) (t i) = A.res inf_le_right (t j) := h i j
    rw [← A.res_eq inf_le_left (t i) hx, e, A.res_eq _ _ hx]
  obtain ⟨a, ha⟩ := A.patch U t he
  refine ⟨a, ?_, ?_⟩
  · intro i
    change A.res (le_iSup U i) a = t i
    exact A.ext (fun x hx => (A.res_eq (le_iSup U i) a hx).trans (ha i x hx))
  · intro b hb
    apply A.ext
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    have e : A.res (le_iSup U i) b = t i := hb i
    rw [← A.res_eq (le_iSup U i) b hi, e, ha i x hi]

def sheaf : TopCat.Sheaf (ModuleCat.{0} ℂ) X := ⟨A.presheaf, A.isSheaf⟩

end Rule

end SharpPeriods.HodgeSheaf
