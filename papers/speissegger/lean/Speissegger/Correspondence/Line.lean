module

public import Speissegger.Frontier

/-!
# Accessible boundary points of an embedded line

Every accessible external limit of an embedded line is a limit at
one of its two infinities. Thus corresponding regular endpoints on
a one-dimensional leaf give only finitely many possible pairs.
-/

@[expose] public section
noncomputable section

open Set Filter Function Topology
namespace Speissegger.Frontier

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} {x : X}

def accessible (C : Set X) : Set X :=
  {x | x ∉ C ∧ ∀ U ∈ 𝓝 x, ∃ T ⊆ U ∩ C, IsPreconnected T ∧ x ∈ closure T}

lemma reaches (e : ℝ ≃ₜ C) (h : x ∈ accessible C) :
    let f := fun u => (e u : X)
    Tendsto f atTop (𝓝 x) ∨ Tendsto f atBot (𝓝 x) := by
  let f := fun u => (e u : X)
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hh (U : Set X) (hu : U ∈ 𝓝 x) : f ⁻¹' U ∈ atTop ∨ f ⁻¹' U ∈ atBot := by
    obtain ⟨T,ht,hc,hx⟩ := h.2 U hu
    let S := f ⁻¹' T
    have heq : f '' S = T := image_preimage_eq_of_subset (fun z hz =>
      ⟨e.symm ⟨z,(ht hz).2⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩)
    have hco : IsPreconnected S := hf.isInducing.isPreconnected_image.mp (heq.symm ▸ hc)
    have hn : ¬ (BddBelow S ∧ BddAbove S) := by
      rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      have hs : S ⊆ Icc a b := fun _ h => ⟨ha h,hb h⟩
      have hm : T ⊆ f '' Icc a b := heq ▸ image_mono hs
      obtain ⟨r,_,he⟩ := closure_minimal hm (isCompact_Icc.image hf.continuous).isClosed hx
      exact h.1 (he ▸ (e r).property)
    by_cases hb : BddAbove S
    · right
      have hm := not_bddBelow_iff.mp (fun ha => hn ⟨ha,hb⟩)
      obtain ⟨b,hb,_⟩ := hm 0
      filter_upwards [eventually_le_atBot b] with c hc
      obtain ⟨a,ha,ha'⟩ := hm c
      exact (ht (hco.ordConnected.out ha hb ⟨ha'.le,hc⟩)).1
    left
    have hm := not_bddAbove_iff.mp hb
    obtain ⟨a,ha,_⟩ := hm 0
    filter_upwards [eventually_ge_atTop a] with c hc
    obtain ⟨b,hb,hb'⟩ := hm c
    exact (ht (hco.ordConnected.out ha hb ⟨hc,hb'.le⟩)).1
  by_cases ha : Tendsto f atTop (𝓝 x)
  · exact .inl ha
  right
  rw [tendsto_def] at ha
  push Not at ha
  obtain ⟨U,hU,hn⟩ := ha
  intro V hV
  rcases hh (U ∩ V) (inter_mem hU hV) with he | he
  · exact (hn (mem_of_superset he (preimage_mono inter_subset_left))).elim
  exact mem_of_superset he (preimage_mono inter_subset_right)

theorem accessible_finite (e : ℝ ≃ₜ C) : (accessible C).Finite := by
  let f := fun u => (e u : X)
  have hu (l : Filter ℝ) [NeBot l] : {x : X | Tendsto f l (𝓝 x)}.Finite := by
    apply Set.Subsingleton.finite
    exact fun _ hx _ hy => tendsto_nhds_unique hx hy
  exact ((hu atTop).union (hu atBot)).subset (fun _ hx => reaches e hx)

omit [T2Space X] in
lemma endpoints {γ : ℝ → X} {s t : ℝ} (hst : s < t)
    (h : ∀ r ∈ Icc s t, ContinuousAt γ r) (hi : MapsTo γ (Ioo s t) C)
    (hs : γ s ∉ C) (ht : γ t ∉ C) : γ s ∈ accessible C ∧ γ t ∈ accessible C := by
  constructor
  · refine ⟨hs,fun U hU => ?_⟩
    have hh : Tendsto γ (𝓝[>] s) (𝓝 (γ s)) := (h s (left_mem_Icc.mpr hst.le)).continuousWithinAt
    obtain ⟨v,hv,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (inter_mem (Ioo_mem_nhdsGT hst) (hh hU))
    refine ⟨γ '' Ioo s v,?_,isPreconnected_Ioo.image γ ?_,mem_closure_of_tendsto hh ?_⟩
    · rintro _ ⟨u,hu,rfl⟩
      exact ⟨(hsub hu).2,hi (hsub hu).1⟩
    · exact fun _ hu => (h _ (Ioo_subset_Icc_self (hsub hu).1)).continuousWithinAt
    filter_upwards [Ioo_mem_nhdsGT hv] with u hu
    exact ⟨u,hu,rfl⟩
  refine ⟨ht,fun U hU => ?_⟩
  have hh : Tendsto γ (𝓝[<] t) (𝓝 (γ t)) := (h t (right_mem_Icc.mpr hst.le)).continuousWithinAt
  obtain ⟨v,hv,hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (inter_mem (Ioo_mem_nhdsLT hst) (hh hU))
  refine ⟨γ '' Ioo v t,?_,isPreconnected_Ioo.image γ ?_,mem_closure_of_tendsto hh ?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨(hsub hu).2,hi (hsub hu).1⟩
  · exact fun _ hu => (h _ (Ioo_subset_Icc_self (hsub hu).1)).continuousWithinAt
  filter_upwards [Ioo_mem_nhdsLT hv] with u hu
  exact ⟨u,hu,rfl⟩

end Speissegger.Frontier
