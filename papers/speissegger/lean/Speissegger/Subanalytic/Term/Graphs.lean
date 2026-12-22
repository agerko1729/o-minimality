module

public import Speissegger.Subanalytic.Term.Syntax
public import Speissegger.Subanalytic.Term.Box

/-! # Encoding expressions, sign regions and piecewise graphs -/

@[expose] public section
noncomputable section

open Set Filter Function Topology
namespace Speissegger.Subanalytic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


open Hilbert16.Projection
namespace Terms
variable [FiniteDimensional ℝ E] {I : Type} {f : E → ℝ} {S : Set E}

theorem Expression.known (h : Expression f) : Known (fun _ : I => univ) (fun _ => f) := by
  induction h with
  | linear L => exact (Known.ident .univ).clm L
  | const a => exact Known.const .univ a
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg
  | div _ _ hf hg => exact hf.div hg
  | power q _ hf => exact hf.abs.rpow (fun _ _ _ => abs_nonneg _) q
  | box _ hr hR ha hf =>
      exact (Known.pi .univ hf).compose (box_known hr hR ha) (fun _ _ _ => mem_univ _)

theorem Basic.encoded (h : Basic S) : Encoded (fun _ : I => S) := by
  induction h with
  | full => exact .univ
  | pos hf => simpa only [mem_univ,true_and] using (hf.known (I := I)).positive
  | zero hf => simpa only [mem_univ,true_and] using (hf.known (I := I)).equation
  | inter _ _ hs ht => exact hs.inter ht

theorem QuantifierFree.encoded (h : QuantifierFree S) : Encoded (fun _ : I => S) := by
  classical
  obtain ⟨t,rfl,hs⟩ := h
  have he := Encoded.all (fun s : t => (hs _ s.property).encoded (I := I))
  simpa only [iUnion_subtype] using he

theorem Piecewise.known (h : Piecewise f) : Known (fun _ : I => univ) (fun _ => f) := by
  classical
  obtain ⟨t,hcov,h⟩ := h
  have ht (s : t) : Known (fun _ : I => s.val) (fun _ => f) := by
    obtain ⟨hs,g,hg,he⟩ := h s.val s.property
    exact ((hg.known (I := I)).restrict hs.encoded (fun _ => subset_univ _)).congr
      (fun _ _ h => (he h).symm)
  unfold Known at ht ⊢
  convert Encoded.all ht using 1
  ext i z
  constructor
  · rintro ⟨_,he⟩
    obtain ⟨s,hs,hz⟩ := hcov z.1
    exact mem_iUnion_of_mem ⟨s,hs⟩ ⟨hz,he⟩
  intro hh
  obtain ⟨_,_,he⟩ := mem_iUnion.mp hh
  exact ⟨mem_univ _,he⟩

end Terms
end Speissegger.Subanalytic
