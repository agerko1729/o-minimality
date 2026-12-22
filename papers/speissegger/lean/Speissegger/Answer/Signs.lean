module

public import Speissegger.Answer.SignLimits
public import Speissegger.Answer.Remainder
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Limits of an oriented leaf in a sign decomposition -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question
set_option autoImplicit false


variable {a b : Option ℝ} {X : Space → Space} {H : Set Space} {γ : ℝ → Space}

lemma fixedSign.monotone {v : Space → ℝ} (h : fixedSign H v)
    {f s : ℝ → ℝ} (hs : ∀ t ∈ times a b, 0 ≤ s t) (hg : MapsTo γ (times a b) H)
    (hd : ∀ t ∈ times a b, HasDerivAt f (s t * v (γ t)) t) :
    MonotoneOn f (times a b) ∨ AntitoneOn f (times a b) := by
  have hc : ContinuousOn f (times a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have he : DifferentiableOn ℝ f (interior (times a b)) :=
    fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  rcases h with h | h
  · left
    apply monotoneOn_of_deriv_nonneg (times_ordered a b).convex hc he
    intro t ht
    have hk := interior_subset ht
    rw [(hd t hk).deriv]
    exact mul_nonneg (hs t hk) (h _ (hg hk))
  right
  apply antitoneOn_of_deriv_nonpos (times_ordered a b).convex hc he
  intro t ht
  have hk := interior_subset ht
  rw [(hd t hk).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (hs t hk) (h _ (hg hk))

theorem oriented.limits (h : oriented X H (times a b) γ) (hi : (times a b).Nonempty)
    (hs : H ⊆ sphere) (hH : signCell X H) :
    ∃ p q, Tendsto γ (leftEnd a) (𝓝 p) ∧ Tendsto γ (rightEnd b) (𝓝 q) ∧
      external (γ '' times a b) ⊆ {p,q} := by
  obtain ⟨s,_,h⟩ := h
  obtain ⟨n,hn,hv,h₁,h₂⟩ := hH
  have hg : MapsTo γ (times a b) H := fun _ ht => (h _ ht).2.2.2
  have hm : MapsTo γ (times a b) (Sphere.visible n) :=
    fun _ ht => ⟨hs (hg ht),hv _ (hg ht)⟩
  let u := fun t => intoChart n (γ t)
  have hu (t) (ht : t ∈ times a b) : HasDerivAt u (s t • chartVelocity n X (u t)) t := by
    have hd := ((Sphere.analytic_read hn (hm ht)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
      (h t ht).2.1
    apply hd.congr_deriv
    rw [map_smul,chartVelocity,show fromChart n (u t) = γ t from Sphere.paint_read hn (hm ht)]
    rfl
  have hs' (t) (ht : t ∈ times a b) := (h t ht).1.le
  have he₁ : MonotoneOn (fun t => (u t).1) (times a b) ∨ AntitoneOn (fun t => (u t).1) (times a b) :=
    h₁.monotone hs' hg fun t ht => by simpa using (hu t ht).hasFDerivAt.fst.hasDerivAt
  have he₂ : MonotoneOn (fun t => (u t).2) (times a b) ∨ AntitoneOn (fun t => (u t).2) (times a b) :=
    h₂.monotone hs' hg fun t ht => by simpa using (hu t ht).hasFDerivAt.snd.hasDerivAt
  obtain ⟨p,hp⟩ := spherical_limit hn (left_times hi) hm (one_sided_both he₁).1 (one_sided_both he₂).1
  obtain ⟨q,hq⟩ := spherical_limit hn (right_times hi) hm (one_sided_both he₁).2 (one_sided_both he₂).2
  have hc : ContinuousOn γ (times a b) := fun t ht => (h _ ht).2.1.continuousAt.continuousWithinAt
  exact ⟨p,q,hp,hq,external_subset hi hc hp hq⟩

end Speissegger.Question
