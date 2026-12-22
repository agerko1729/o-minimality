module

public import Speissegger.Limits.Trace

@[expose] public section

/-!
# Arbitrary cuts in definable total preorders

A cofinal ultrafilter removes the unary restriction
hypothesis used in the inductive proof of traces.
-/

noncomputable section
open Set Filter Topology Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.Limits

set_option autoImplicit false

variable {A E F : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {L : Set Atom}

variable {R : E → E → Prop} {C : Set E}

theorem OrderTest.ultrafilter (h : OrderTest L R) (hc : C.Nonempty) :
    ∃ u : Ultrafilter E, ∀ x ∈ C, ∀ᶠ y in u, R x y ∧ y ∈ C := by
  classical
  let S := fun x => {y | R x y ∧ y ∈ C}
  have cond (T : Finset (Set E)) (hT : (↑T : Set (Set E)) ⊆ S '' C) :
      ∃ y ∈ C, ∀ P ∈ T, y ∈ P := by
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨x,hx⟩ := hc
      exact ⟨x,hx,by simp⟩
    | @insert P T hn ih =>
      have hsub : (↑T : Set (Set E)) ⊆ S '' C := fun _ hx => hT (Finset.mem_insert_of_mem hx)
      obtain ⟨y,hy,hh⟩ := ih hsub
      obtain ⟨x,hx,rfl⟩ := hT (Finset.mem_insert_self _ _)
      rcases h.total x y with hi | hi
      · refine ⟨y,hy,fun Q hQ => ?_⟩
        rcases Finset.mem_insert.mp hQ with rfl | hQ
        · exact ⟨hi,hy⟩
        exact hh _ hQ
      refine ⟨x,hx,fun Q hQ => ?_⟩
      rcases Finset.mem_insert.mp hQ with rfl | hQ
      · exact ⟨(h.total x x).elim id id,hx⟩
      obtain ⟨z,hz,rfl⟩ := hsub hQ
      exact ⟨h.trans (hh _ hQ).1 hi,hx⟩
  obtain ⟨u,hu⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty (S '' C)
    (fun T hT => by obtain ⟨x,_,hx⟩ := cond T hT; exact ⟨x,Set.mem_sInter.mpr hx⟩)
  exact ⟨u,fun x hx => hu (mem_image_of_mem _ hx)⟩

theorem definable_lower (ht : Tests L) (h : OrderTest L R) (hc : Lower R C) : Definable L C := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact .empty
  obtain ⟨u,hu⟩ := h.ultrafilter hne
  let S := {z : E × E | R z.2 z.1}
  have hs : Definable L S := h.test DefMap.var.snd DefMap.var.fst
  have hmem : ∀ᶠ y in u, y ∈ C := by
    obtain ⟨x,hx⟩ := hne
    exact (hu x hx).mono fun _ k => k.2
  have he : C = trace u id S := by
    ext x
    constructor
    · exact fun hx => (hu x hx).mono fun _ k => k.1
    intro htr
    obtain ⟨y,hy,hxy⟩ := (hmem.and htr).exists
    exact hc hxy hy
  rw [he]
  exact definable_trace ht _ _ hs

end Speissegger.Limits
