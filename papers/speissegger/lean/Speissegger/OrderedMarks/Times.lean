module

public import DulacOmin.ReturnChain

@[expose] public section

/-! # Marks in chronological order on a single trajectory -/

noncomputable section
open Set

namespace Speissegger.OrderedMarks

set_option autoImplicit false

variable {E : Type} {γ η : ℝ → E} {s r t : ℝ} {m : ℕ} {p : Fin m → E}

def Records (γ : ℝ → E) (s t : ℝ) (p : Fin m → E) : Prop :=
  ∃ f : Fin m → ℝ, Monotone f ∧ ∀ i, f i ∈ Icc s t ∧ γ (f i) = p i

theorem Records.last (h : s ≤ t) (hp : ∀ i, p i = γ t) : Records γ s t p :=
  ⟨fun _ => t,monotone_const,fun i => ⟨right_mem_Icc.mpr h,(hp i).symm⟩⟩

theorem Records.shift (h : Records γ 0 t p) (he : ∀ a ∈ Icc 0 t, η (s+a) = γ a) :
    Records η s (s+t) p := by
  obtain ⟨f,hf,hp⟩ := h
  refine ⟨fun i => s+f i,fun i j hi => by linarith [hf hi],fun i => ?_⟩
  obtain ⟨hq,hq'⟩ := hp i
  exact ⟨⟨by linarith [hq.1],by linarith [hq.2]⟩,(he _ hq).trans hq'⟩

theorem Records.prepend {u : Fin (m+1) → E} (h : Records γ r t (fun i => u i.succ))
    (h₀ : r ∈ Icc s t) (he : γ r = u 0) : Records γ s t u := by
  obtain ⟨f,hf,hp⟩ := h
  let g : Fin (m+1) → ℝ := Fin.cons r f
  refine ⟨g,?_,?_⟩
  · intro i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact fun _ => le_rfl
      | succ j => simpa [g] using (hp j).1.1
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        intro hi
        change i.val+1 ≤ 0 at hi
        omega
      | succ j =>
        intro hi
        simpa [g] using hf (Fin.succ_le_succ_iff.mp hi)
  intro i
  induction i using Fin.cases with
  | zero => simpa [g] using And.intro h₀ he
  | succ i => simpa [g] using And.intro (Icc_subset_Icc_left h₀.1 (hp i).1) (hp i).2

end Speissegger.OrderedMarks
