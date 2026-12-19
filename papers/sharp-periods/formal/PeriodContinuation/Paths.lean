module

public import PeriodGeometry.RealPull
public import PeriodDomains.Contraction

@[expose] public section

/-!
# Path-independent evaluation of a continued horizontal germ

The initial vector can be chosen separately at each starting point.
Only its evaluation is fixed at the end of every path.
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Continuation

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal Set Filter Matrix

open scoped Topology

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
variable {n s r : ℕ} {A : ℝ}

/-- Horizontal transport on a path is specified by germs in the
original (possibly singular) equation. No lift to a sector or
globally single-valued horizontal vector is part of the input. -/
def Continues (S : Horizontal.System n s r A) (W : Set α)
    (z : α → Space n) (R : α → Horizontal.Vector r → Prop) :=
  ∀ x ∈ W, ∃ c : Horizontal.Vector r, ∀ y (γ : Path x y), (∀ t, γ t ∈ W) →
    ∃ v : unitInterval → Horizontal.Vector r,
      S.Branch univ (fun t => z (γ t)) v ∧ v 0 = c ∧ R y (v 1)

variable {S : Horizontal.System n s r A} {W T : Set α}
  {z w : α → Space n} {R : α → Horizontal.Vector r → Prop}

theorem Continues.mono (h : Continues S W z R) (ht : T ⊆ W) : Continues S T z R :=
  fun x hx => let ⟨c,hc⟩ := h x (ht hx)
              ⟨c,fun y γ hγ => hc y γ (fun t => ht (hγ t))⟩

theorem of_branch {v : α → Horizontal.Vector r}
    (h : S.Branch W z v) (he : ∀ x ∈ W, R x (v x)) : Continues S W z R := by
  intro x _
  refine ⟨v x,fun y γ hγ => ⟨fun t => v (γ t),?_,by simp,by simpa using he (γ 1) (hγ 1)⟩⟩
  intro t _ hz
  obtain ⟨U,ho,hu,hi,X,hX,hv⟩ := h _ (hγ t) hz
  refine ⟨U,ho,hu,hi,X,hX,?_⟩
  have hm : Tendsto γ (𝓝[univ] t) (𝓝[W] (γ t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨γ.continuous.continuousWithinAt,Eventually.of_forall hγ⟩
  exact hm.eventually hv

/-- On a domain admitting a continuous choice of logarithms,
one vector in the normalized frame suffices along all paths
starting at the chosen point. -/
theorem Continues.lift (h : Continues S W z R) (hw : ContinuousOn w W)
    (hz : ∀ x ∈ W, z x ∈ regularDisc n s 1)
    (hl : ∀ x ∈ W, Cover.proj s (w x) = z x) {x : α} (hx : x ∈ W) :
    ∃ c : Horizontal.Vector r, ∀ y, JoinedIn W x y → R y (S.normalized (w y) *ᵥ c) := by
  obtain ⟨u,hu⟩ := h x hx
  refine ⟨S.inverse (w x) *ᵥ u,?_⟩
  rintro y ⟨γ,hγ⟩
  obtain ⟨v,hv,h₀,h₁⟩ := hu y γ hγ
  let f := fun t => w (γ t)
  have hf : ContinuousOn f univ := hw.comp γ.continuous.continuousOn (fun t _ => hγ t)
  have ht := hv.lift S Subset.rfl hf (fun t _ => hz _ (hγ t)) (fun t _ => hl _ (hγ t))
  have hc := S.coefficient_constant _ _ _ ht 0 (mem_univ _) 1
    (isPreconnected_univ.subset_connectedComponentIn (mem_univ _) Subset.rfl (mem_univ _))
  have hm : f 1 ∈ Cover.domain n s A := by
    change Cover.proj s (w (γ 1)) ∈ polydisc n A
    rw [hl _ (hγ 1)]
    exact fun i => ((hz _ (hγ 1)).1 i).trans S.radius
  have he := S.coefficient_apply f v hm
  rw [hc] at he
  rw [← he] at h₁
  simpa only [f,Horizontal.System.coefficient,Path.source,Path.target,h₀] using h₁


end SharpPeriods.Continuation
