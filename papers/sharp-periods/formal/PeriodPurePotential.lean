module

public import PeriodPurePotential.Models

@[expose] public section

/-! # Local potentials and the maximum principle on compact spaces. -/

noncomputable section

open Set Function Filter
open scoped Topology Classical
namespace SharpPeriods.PurePotential
open AlgebraicBundleSheet
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
def BasisAt (x : X) := ∀U∈𝓝 x,∃V∈𝓝 x,V⊆U ∧ IsPathConnected V

theorem basis [LocallyPathConnectedSpace X] (x : X) : BasisAt x := by
  intro s hs
  obtain ⟨v,⟨hv,hp⟩,he⟩ := (LocallyPathConnectedSpace.path_connected_basis x).mem_iff.mp hs
  exact ⟨v,hv,he,hp⟩

theorem local_paths (h : ∀x:X,BasisAt x) : LocallyPathConnectedSpace X := by
  refine ⟨fun x => ⟨fun s => ⟨?_,?_⟩⟩⟩
  · intro hs
    obtain ⟨v,hv,he,hp⟩ := h x s hs
    exact ⟨v,⟨hv,hp⟩,he⟩
  · rintro ⟨v,⟨hv,_⟩,he⟩
    exact mem_of_superset hv he

theorem BasisAt.map {x : X} (h : BasisAt x) {f : X → Y} (hc : Continuous f) (ho : IsOpenMap f) :
    BasisAt (f x) := by
  intro s hs
  obtain ⟨v,hv,he,hp⟩ := h _ (hc.continuousAt.preimage_mem_nhds hs)
  exact ⟨_,ho.image_mem_nhds hv,image_subset_iff.mpr he,hp.image hc⟩

theorem paths [LocallyPathConnectedSpace Y] {g : X → Y} (h : IsLocalHomeomorph g) :
    LocallyPathConnectedSpace X := by
  refine local_paths fun x => ?_
  obtain ⟨e,hx,_⟩ := h x
  have : LocallyPathConnectedSpace e.source := e.isOpenEmbedding_restrict.locallyPathConnectedSpace
  exact (basis (⟨x,hx⟩ : e.source)).map continuous_subtype_val (show IsOpen e.source from e.open_source).isOpenEmbedding_subtypeVal.isOpenMap

structure Regular (u : X → ℝ) (x : X) : Prop where
  paths : BasisAt x
  cont : ContinuousAt u x
  max : IsLocalMax u x → ∀ᶠ y in 𝓝 x,u y=u x

theorem Regular.map {u : Y → ℝ} {x : X} {f : X → Y} (h : Regular (u ∘ f) x)
    (hc : Continuous f) (ho : IsOpenMap f) : Regular u (f x) where
  paths := h.paths.map hc ho
  cont := (show Tendsto u (Filter.map f (𝓝 x)) _ from h.cont).mono_left (ho.nhds_le x)
  max p := ho.nhds_le x (h.max (hc.continuousAt.eventually p))

theorem Regular.constant [CompactSpace X] {u : X → ℝ} (h : ∀x,Regular u x) :
    IsLocallyConstant u := by
  have := local_paths (fun x => (h x).paths)
  exact PurePotential.constant (continuous_iff_continuousAt.mpr fun x => (h x).cont)
    (fun x => (h x).max)

theorem Models.regular {J : Type} [Fintype J] {A : Domain X J} {u : X → ℝ}
    {x : X} {g : Vec J → ℂ} (h : Models A u x g) : Regular u x := by
  have := paths A.homeo
  exact ⟨basis x,h.continuous,fun hm => (h.max hm).1⟩


structure Claims : Prop where
  primitive : ∀ {J X : Type} [Fintype J] [TopologicalSpace X] (A : Domain X J)
    (f : J → A.Scalar), (∀ i j,A.partial' i (f j) = A.partial' j (f i)) → ∀ x,
    ∃g : Vec J → ℂ, AnalyticAt ℂ g (A.q x) ∧
      ∀ᶠy in 𝓝 x, AnalyticAt ℂ g (A.q y) ∧ ∀i, D i g (A.q y)=(f i).val y
  maximum : ∀ {J X : Type} [Fintype J] [TopologicalSpace X] (A : Domain X J)
    (u : X → ℝ) (x : X) (g : Vec J → ℂ), Models A u x g → IsLocalMax u x →
    (∀ᶠy in 𝓝 x,u y=u x) ∧ ∀i,D i g (A.q x)=0
  constant : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] (u : X → ℝ),
    (∀x,Regular u x) → IsLocallyConstant u

theorem verified : Claims where
  primitive := local_primitive
  maximum _ _ _ _ := Models.max
  constant _ := Regular.constant

end SharpPeriods.PurePotential
