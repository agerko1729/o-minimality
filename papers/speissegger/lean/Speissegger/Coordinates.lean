module

public import Speissegger.FamilyQuestion

/-! # Named sets are first-order definable in ordinary coordinates

This verification uses only the two statement files and Mathlib.
-/

@[expose] public section
noncomputable section
open Set FirstOrder.Language FirstOrder.Language.Structure
namespace Speissegger.FamilyQuestion

set_option autoImplicit false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
  {L : FirstOrder.Language} [L.Structure ℝ]

theorem Names.definable (h : Names L S) {n : ℕ} (e : (Fin n → ℝ) →L[ℝ] E) :
    (∅ : Set ℝ).Definable L (e ⁻¹' S) := by
  obtain ⟨R,hR⟩ := h n e
  apply empty_definable_iff.mpr
  refine ⟨R.formula Term.var,?_⟩
  ext x
  simpa only [mem_preimage,mem_ofPred_eq,Formula.realize_rel,Term.realize_var] using (hR x).symm

theorem Names.given [FiniteDimensional ℝ E] (h : Names L S) : Given L S := by
  let e := (Module.finBasis ℝ E).equivFunL
  refine ⟨Module.finrank ℝ E,e.symm ⁻¹' S,e.toContinuousLinearMap,
    (h.definable e.symm.toContinuousLinearMap).mono (empty_subset _),?_⟩
  ext x
  change x ∈ S ↔ e.symm (e x) ∈ S
  rw [e.symm_apply_apply]

theorem names_forward (d : Question.germs → ℝ) {X : Question.Space → Question.Space}
    {W : Set Question.Space} {C : Set (Set Question.Space)}
    (hX : Question.AnalyticField X) (hC : Question.Sections W C) :
    Names (Question.expansion d) (Question.forwardGraph X W C) := by
  intro k e
  exact ⟨.named _ (.inl (.inr ⟨X,W,C,e,hX,hC,rfl⟩)),fun _ => Iff.rfl⟩

theorem names_graph (d : Question.germs → ℝ) (f : Question.germs) (a : ℝ)
    (h : Question.allowed d f a) :
    Names (Question.expansion d) (Question.graph (Ioo 0 a) f.val) := by
  intro k e
  exact ⟨.named _ (.inr ⟨f,a,e,h,rfl⟩),fun _ => Iff.rfl⟩

end Speissegger.FamilyQuestion
