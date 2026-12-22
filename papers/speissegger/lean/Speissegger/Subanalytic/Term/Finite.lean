module

public import Speissegger.Subanalytic.Term.Algebra
public import Mathlib.Topology.Compactification.StoneCech

/-!
# Passage from local expressions to a finite partition

Basic subsets form clopen sets in the ultrafilter space. A finite
subcover there restricts to a finite cover of the original points.
-/

@[expose] public section
noncomputable section

open Set Filter Function Topology
namespace Speissegger.Subanalytic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


private lemma finite_cover {X : Type} {S : Set X} {P : Set X → Prop}
    (h : ∀ u : Ultrafilter X, S ∈ u → ∃ T, P T ∧ T ∈ u) :
    ∃ t : Finset (Set X), (∀ x ∈ S, ∃ T ∈ t, x ∈ T) ∧ ∀ T ∈ t, P T := by
  classical
  let U := fun T : {T // P T} => {u : Ultrafilter X | T.val ∈ u}
  have he : {u : Ultrafilter X | S ∈ u} ⊆ ⋃ T, U T := by
    intro u hu
    obtain ⟨T,hT,ht⟩ := h u hu
    exact mem_iUnion_of_mem ⟨T,hT⟩ ht
  obtain ⟨s,hs⟩ := (ultrafilter_isClosed_basic S).isCompact.elim_finite_subcover U
    (fun T => ultrafilter_isOpen_basic T.val) he
  refine ⟨s.image Subtype.val,?_,?_⟩
  · intro x hx
    have hh : (pure x : Ultrafilter X) ∈ ⋃ T ∈ s, U T := hs hx
    obtain ⟨T,hT,hx⟩ := mem_iUnion₂.mp hh
    exact ⟨T.val,Finset.mem_image_of_mem _ hT,hx⟩
  intro T hT
  obtain ⟨U,_,rfl⟩ := Finset.mem_image.mp hT
  exact U.property

theorem Compatible.eliminate {S : Set E} (h : Compatible S) : Terms.QuantifierFree S := by
  have hh (u : Ultrafilter E) (hu : S ∈ u) :
      ∃ T, (Terms.Basic T ∧ T ⊆ S) ∧ T ∈ u := by
    obtain ⟨T,hT,ht,hs⟩ := h (Terms.algebra u) (Terms.identity u) hu
    exact ⟨T,⟨hT,hs⟩,ht⟩
  obtain ⟨t,ht,hT⟩ := finite_cover hh
  refine ⟨t,?_,fun s hs => (hT s hs).1⟩
  ext x
  constructor
  · intro hx
    obtain ⟨s,hs,hx⟩ := ht x hx
    exact mem_iUnion₂.mpr ⟨s,hs,hx⟩
  rintro hx
  obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp hx
  exact (hT s hs).2 hx

theorem Respects.coordinate {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (h : Respects f) (L : F →L[ℝ] ℝ) : Terms.Piecewise (L ∘ f) := by
  have hh (u : Ultrafilter E) (_ : univ ∈ u) :
      ∃ T, (Terms.Basic T ∧ ∃ g, Terms.Expression g ∧ EqOn (L ∘ f) g T) ∧ T ∈ u := by
    have hv := h (Terms.algebra u) (Terms.identity u) L
    obtain ⟨g,hg,T,hT,ht,hs⟩ := hv
    exact ⟨T,⟨hT,g,hg,hs⟩,ht⟩
  obtain ⟨t,ht,hT⟩ := finite_cover hh
  exact ⟨t,fun x => ht x (mem_univ _),hT⟩

theorem Respects.piecewise {f : E → ℝ} (h : Respects f) : Terms.Piecewise f :=
  h.coordinate (ContinuousLinearMap.id ℝ ℝ)

end Speissegger.Subanalytic
