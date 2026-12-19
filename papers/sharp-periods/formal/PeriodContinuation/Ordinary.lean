module

public import PeriodContinuation.Paths

@[expose] public section

/-!
# Path-independent evaluations of ordinary flat connections
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Continuation

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal Set Filter

open scoped Topology

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
  {n s j r : ℕ} {A : ℝ}

/-- Local agreement with a section of the original equation. -/
def HorizontalGerms (B : Ordinary j r) (p : α → Space j) (v : α → Horizontal.Vector r) :=
  ∀ x, ∃ U, IsOpen U ∧ U ⊆ B.base ∧ p x ∈ U ∧
    ∃ X, Section U B.left X ∧ ∀ᶠ y in 𝓝 x, v y = X (p y)

def Transported (B : Ordinary j r) (W : Set α)
    (p : α → Space j) (R : α → Horizontal.Vector r → Prop) :=
  ∀ x ∈ W, ∃ c : Horizontal.Vector r, ∀ y (γ : Path x y), (∀ t, γ t ∈ W) →
    ∃ v : unitInterval → Horizontal.Vector r,
      HorizontalGerms B (fun t => p (γ t)) v ∧ v 0 = c ∧ R y (v 1)

variable {B : Ordinary j r} {U : Set α} {p : α → Space j} {R : α → Horizontal.Vector r → Prop}

theorem transported_of_germs {v : α → Horizontal.Vector r}
    (h : ∀ x ∈ U, ∃ V, IsOpen V ∧ V ⊆ B.base ∧ p x ∈ V ∧
      ∃ X, Section V B.left X ∧ ∀ᶠ y in 𝓝[U] x, v y = X (p y))
    (hr : ∀ x ∈ U, R x (v x)) : Transported B U p R := by
  intro x _
  refine ⟨v x,fun y γ hγ => ⟨fun t => v (γ t),?_,by simp,by simpa using hr (γ 1) (hγ 1)⟩⟩
  intro t
  obtain ⟨V,ho,hu,hi,X,hX,hv⟩ := h _ (hγ t)
  have hm : Tendsto γ (𝓝 t) (𝓝[U] (γ t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨γ.continuous.continuousAt,Eventually.of_forall hγ⟩
  exact ⟨V,ho,hu,hi,X,hX,hm.eventually hv⟩

theorem transported_of_solution {k : ℕ} {W : Set (RealSpace k)} {f : RealSpace k → Space j}
    {v : RealSpace k → Horizontal.Vector r} (h : B.RealSolution W f v)
    {T : RealSpace k → Horizontal.Vector r → Prop} (hr : ∀ x ∈ W, T x (v x)) : Transported B W f T := by
  apply transported_of_germs _ hr
  intro x hx
  obtain ⟨V,ho,hu,hi,X,hX,hv⟩ := h.germ hx
  exact ⟨V,ho,hu,hi,X,hX,hv.filter_mono nhdsWithin_le_nhds⟩

theorem Transported.chart (h : Transported B U p R)
    (C : B.Chart n s A) {W : Set β} {π : β → α} {z : β → Space n}
    (hπ : Continuous π) (hm : ∀ y ∈ W, π y ∈ U ∧ p (π y) = C.map (z y)) :
    Continues C.system W z (fun x => R (π x)) := by
  intro x hx
  obtain ⟨c,hc⟩ := h _ (hm _ hx).1
  refine ⟨c,fun y γ hγ => ?_⟩
  obtain ⟨v,hv,h₀,h₁⟩ := hc _ (γ.map hπ) (fun t => (hm _ (hγ t)).1)
  refine ⟨v,?_,h₀,h₁⟩
  intro t _ hz
  obtain ⟨V,ho,_,hi,X,hX,hval⟩ := hv t
  have he (u) : p (γ.map hπ u) = C.map (z (γ u)) := (hm _ (hγ u)).2
  have hh : z (γ t) ∈ C.source V :=
    ⟨⟨fun i => (hz.1 i).trans C.radius,hz.2⟩,by change C.map _ ∈ V; rwa [← he]⟩
  refine ⟨C.source V,C.source_open ho,inter_subset_left,hh,_,C.section_pull hX,?_⟩
  filter_upwards [hval.filter_mono nhdsWithin_le_nhds] with u hu
  exact hu.trans (congrArg X (he u))


end SharpPeriods.Continuation
