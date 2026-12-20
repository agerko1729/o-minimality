module

public import Mathlib.Topology.Sequences

@[expose] public section

/-!
# Compact lifting of convergent sequences
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.Hypercover

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Every convergent sequence has, after passage to a subsequence,
convergent lifts respecting the limit. -/
def Lifts (f : X → Y) : Prop := ∀ (x : ℕ → Y) (b : Y), Tendsto x atTop (𝓝 b) →
  ∃ (φ : ℕ → ℕ) (y : ℕ → X) (a : X),
    StrictMono φ ∧ Tendsto y atTop (𝓝 a) ∧ f a = b ∧ ∀ n, f (y n) = x (φ n)

namespace Lifts
variable {f : X → Y} {g : Y → Z}

theorem section_ (s : Y → X) (hs : Continuous s) (h : RightInverse s f) : Lifts f :=
  fun x b hx => ⟨id,s ∘ x,s b,strictMono_id,(hs.tendsto b).comp hx,h b,fun _ => h _⟩

theorem surjective (h : Lifts f) : Surjective f := by
  intro b
  obtain ⟨_,_,a,_,_,he,_⟩ := h (fun _ => b) b tendsto_const_nhds
  exact ⟨a,he⟩

theorem comp (hg : Lifts g) (hf : Lifts f) : Lifts (g ∘ f) := by
  intro x b hx
  obtain ⟨φ,u,c,hφ,hu,hc,eu⟩ := hg x b hx
  obtain ⟨ψ,v,d,hψ,hv,hd,ev⟩ := hf u c hu
  exact ⟨φ ∘ ψ,v,d,hφ.comp hψ,hv,by simp [hd,hc],fun i => by simp [ev,eu]⟩

theorem of_comp (h : Lifts (g ∘ f)) (hf : Continuous f) : Lifts g := by
  intro x b hx
  obtain ⟨φ,u,c,hφ,hu,hc,eu⟩ := h x b hx
  exact ⟨φ,f ∘ u,f c,hφ,(hf.tendsto c).comp hu,hc,eu⟩

end Lifts

end SharpPeriods.Hypercover
