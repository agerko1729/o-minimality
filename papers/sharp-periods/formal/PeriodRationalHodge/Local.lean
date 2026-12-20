module

public import PeriodRationalHodge.Path

@[expose] public section

/-!
# Inverse dual transport gives germs of flat sections and preserves every parallel subset
-/

noncomputable section

open Set Filter Function Module
open scoped Classical Topology

namespace SharpPeriods.RationalHodge

open RelativeBetti unitInterval
variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X) (k : ℕ)
  (h : Local.Stable F) {s t : S} (γ : Path s t) (i : I) {x : S} (hx : γ i = x)

theorem nearby (v : F.V k s) (j : Joins S) : ∃ a ∈ F.germs k (γ i),
    a (γ i) = along F k h γ i rfl v ∧ ∀ᶠ u in 𝓝 i, a (γ u) = along F k h γ u rfl v := by
  let _ : LocallyPathConnectedSpace I := Convex.locallyPathConnectedSpace ℝ (convex_Icc _ _)
  obtain ⟨a,ha,he⟩ := (Local.system F k h j).onto (γ i) (along F k h γ i rfl v)
  refine ⟨a,ha,he,?_⟩
  obtain ⟨U,hU,hg⟩ := ha
  filter_upwards [joins I i _ (γ.continuous.continuousAt hU)] with u hu
  obtain ⟨δ,hδ⟩ := hu
  refine LinearMap.ext fun b => ?_
  obtain ⟨b,rfl⟩ := (chain F k h γ u rfl).surjective b
  have e : F.Travels k (δ.map γ.continuous) (chain F k h γ i rfl b) (chain F k h γ u rfl b) :=
    (Local.segment F k γ h δ _ _).mpr ((enters F k h γ i rfl b).trans (enters F k h γ u rfl b).symm)
  rw [← hg _ hδ _ _ e,he,evaluate,evaluate]

theorem transport (j : Joins S) (T : ∀ x, Set (F.V k x))
    (p : Hodge.Parallel (F.germs k) (fun x v => v ∈ T x)) :
    Agrees (along F k h γ i hx) (T s) (T x) := by
  intro v
  let g (u : I) := along F k h γ u rfl v ∈ T (γ u)
  have eq (u : I) {z : S} (hz : γ u = z) : g u = (along F k h γ u hz v ∈ T z) := by subst z; rfl
  have c : IsLocallyConstant g := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro u
    obtain ⟨a,ha,he,hu⟩ := nearby F k h γ u v j
    filter_upwards [hu,γ.continuous.continuousAt.eventually (p _ a ha)] with w hw hp
    exact propext (by simpa only [g,hw,he] using hp)
  have ee := c.apply_eq_of_preconnectedSpace i 0
  rw [eq i hx,eq 0 γ.source,original] at ee
  exact iff_of_eq ee

end SharpPeriods.RationalHodge
