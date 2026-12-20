module

public import PeriodRelativeBettiLocal.System

@[expose] public section

/-!
# Flatness detected by the original relative homology classes along a path
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Local

open scoped BigOperators

open scoped Topology Classical
open CategoryTheory Set Filter Cycles.Transport unitInterval

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X) (k : ℕ)
  {s t : S} (γ : Path s t) (w : ∀ i, F.hom k (γ i))

theorem trace_test (h : F.Carries k γ w) {U : Set S} (ho : IsOpen U)
    {i j : I} (δ : Path i j) (hδ : ∀ l, γ (δ l) ∈ U) (v : Cohomology (F.tube U) k) :
    F.trace k U v (γ i) (w i) = F.trace k U v (γ j) (w j) := by
  let g (l : I) := F.trace k U v (γ l) (w l)
  have he : IsLocallyConstant (g ∘ δ) := (IsLocallyConstant.iff_eventually_eq _).mpr fun l =>
    δ.continuous.continuousAt.eventually (h (δ l) _ ⟨U,ho.mem_nhds (hδ l),F.trace_flat k U v⟩)
  simpa only [Function.comp_apply,Path.source,Path.target] using he.apply_eq_of_preconnectedSpace 0 1

theorem carries_iff (hb : Stable F) : F.Carries k γ w ↔ F.constant k γ w := by
  let _ : LocallyPathConnectedSpace I := Convex.locallyPathConnectedSpace ℝ (convex_Icc _ _)
  constructor
  · intro h
    rcases hb with h' | h'
    · exact (F.carries_iff k γ w h').mp h
    let g (i : I) := F.enter k γ i rfl (w i)
    have he : IsLocallyConstant g := by
      refine (IsLocallyConstant.iff_eventually_eq _).mpr fun i => ?_
      obtain ⟨U,hu,_,hv⟩ := h'.tubes (γ i) univ univ_mem
      filter_upwards [joins I i _ (γ.continuous.continuousAt (U.isOpen.mem_nhds hu))] with j hj
      obtain ⟨δ,hδ⟩ := hj
      have ht : γ j ∈ U := by simpa using hδ 1
      obtain ⟨a,ha,_⟩ := travels F k (δ.map γ.continuous) h'.stable (w i)
      have eq : a = w j := by
        apply Module.eval_apply_injective ℂ
        refine LinearMap.ext fun v => ?_
        obtain ⟨b,rfl⟩ := (bijective_pull k _ (hv _ ht k)).2 v
        rw [← F.trace_at k ht b]
        exact ((F.trace_flat k U b) (δ.map γ.continuous) hδ _ _ ha).symm.trans
          (trace_test F k γ w h U.isOpen δ hδ b)
      exact ((segment F k γ h'.stable δ _ _).mp (eq ▸ ha)).symm
    exact he.apply_eq_of_preconnectedSpace
  · intro h i u hu
    obtain ⟨W,hW,hw⟩ := hu
    have hh : γ ⁻¹' W ∈ 𝓝 i := γ.continuous.continuousAt hW
    filter_upwards [joins I i _ hh] with j hj
    obtain ⟨δ,hδ⟩ := hj
    exact (hw (δ.map γ.continuous) hδ _ _ ((segment F k γ hb δ _ _).mpr (h i j))).symm

theorem endpoint (hb : Stable F) (a : F.hom k s) (b : F.hom k t) :
    F.Travels k γ a b ↔ ∃! z : ∀ i, F.hom k (γ i), F.Carries k γ z ∧
      F.atTime k γ z 0 γ.source = a ∧ F.atTime k γ z 1 γ.target = b := by
  constructor
  · intro h
    let v := fun i => lift F k γ hb a i rfl
    refine ⟨v,⟨(carries_iff F k γ v hb).mpr (lift_constant F k γ hb a),?_,?_⟩,?_⟩
    · apply faithful F k γ hb 0 γ.source
      rw [F.enters_atTime]
      exact enters F k γ hb a 0 rfl
    · apply faithful F k γ hb 1 γ.target
      rw [F.enters_atTime]
      exact (enters F k γ hb a 1 rfl).trans h
    · rintro z ⟨hz,ha,_⟩
      funext i
      apply faithful F k γ hb i rfl
      rw [show F.enter k γ i rfl (v i) = _ from enters F k γ hb a i rfl,← ha,F.enters_atTime]
      exact (carries_iff F k γ z hb).mp hz i 0
  · rintro ⟨z,⟨hz,rfl,rfl⟩,_⟩
    change F.enter k γ 0 γ.source _ = F.enter k γ 1 γ.target _
    rw [F.enters_atTime,F.enters_atTime]
    exact (carries_iff F k γ z hb).mp hz 0 1

end SharpPeriods.RelativeBetti.Local
