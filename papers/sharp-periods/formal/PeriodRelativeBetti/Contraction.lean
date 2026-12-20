module

public import PeriodRelativeBetti.Rule
public import PeriodCycles.Subdivision
public import PeriodCycles.Segments

@[expose] public section

/-!
# A basis of open contractible neighborhoods for unions of open faces
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open CategoryTheory Set Filter unitInterval Cycles.Transport.Flags
open scoped Topology Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

structure Contraction (x : X) (U : Set X) where
  path : C(I × ↥U,X)
  start : ∀ z, path (0,z) = x
  finish : ∀ z, path (1,z) = z.val
  within : ∀ i z, path (i,z) ∈ U

def ContractsAt (x : X) :=
  ∀ W ∈ 𝓝 x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ Nonempty (Contraction x U)

def Contracts (S : Type) [TopologicalSpace S] := ∀ x : S, ContractsAt x

theorem Contracts.joins (h : Contracts X) : Joins X := by
  intro x W hW
  obtain ⟨U,ho,hx,hU,⟨K⟩⟩ := h x W hW
  filter_upwards [ho.mem_nhds hx] with y hy
  let z : U := ⟨y,hy⟩
  let γ : Path x y := ⟨⟨fun i => K.path (i,z),K.path.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    K.start z,K.finish z⟩
  exact ⟨γ,fun i => hU (K.within i z)⟩

theorem ContractsAt.map {x : X} (h : ContractsAt x) {f : X → Y} (hf : Topology.IsOpenEmbedding f) :
    ContractsAt (f x) := by
  intro W hW
  obtain ⟨U,ho,hx,hU,⟨K⟩⟩ := h _ (hf.continuous.continuousAt hW)
  let g : ↥(f '' U) → ↥U := fun z => ⟨z.property.choose,z.property.choose_spec.1⟩
  have eq (z : ↥(f '' U)) : f (g z).val = z.val := z.property.choose_spec.2
  have hg : Continuous g := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    apply hf.isEmbedding.isInducing.continuous_iff.mpr
    exact continuous_subtype_val.congr fun z => (eq z).symm
  refine ⟨f '' U,hf.isOpenMap _ ho,mem_image_of_mem _ hx,image_subset_iff.mpr hU,⟨?_⟩⟩
  exact {
    path := ⟨fun z => f (K.path (z.1,g z.2)),
      hf.continuous.comp (K.path.continuous.comp (continuous_fst.prodMk (hg.comp continuous_snd)))⟩
    start := fun z => congrArg f (K.start (g z))
    finish := fun z => (congrArg f (K.finish (g z))).trans (eq z)
    within := fun i z => mem_image_of_mem _ (K.within i (g z)) }

theorem Contracts.homeo (h : Contracts X) (e : X ≃ₜ Y) : Contracts Y := by
  rintro y
  obtain ⟨x,rfl⟩ := e.surjective y
  exact (h x).map e.isOpenEmbedding


open Cycles.Chains (line space_line)
variable {V : Type} [Fintype V] (D : Set (Face V))

private theorem interval_mem (x y : unionFaces D) (h : support x.val ⊆ support y.val) (i : I) :
    line i x.val y.val ∈ unionFaces D := by
  by_cases hz : i = 0
  · simp [hz]
  have hi : 0 < i.val := lt_of_le_of_ne i.2.1 (fun he => hz (Subtype.ext he.symm))
  have ha := sub_nonneg.mpr i.2.2
  let u := line i x.val y.val
  have he (j : V) : u j = (1-i.val)*x.val j + i.val*y.val j := rfl
  have hu : u ∈ std V := by
    refine ⟨fun j => add_nonneg (mul_nonneg ha (x.2.1.1 j)) (mul_nonneg hi.le (y.2.1.1 j)),?_⟩
    simp [he,Finset.sum_add_distrib,← Finset.mul_sum,x.2.1.2,y.2.1.2]
  have hs : support u = support y.val := by
    ext j
    simp only [mem_support]
    by_cases h₀ : y.val j = 0
    · have h₁ : x.val j = 0 := not_ne_iff.mp (fun hx => (mem_support _).mp (h ((mem_support _).mpr hx)) h₀)
      simp [h₀,h₁,he]
    · have hh : 0 < u j := add_pos_of_nonneg_of_pos (mul_nonneg ha (x.2.1.1 j))
        (mul_pos hi (lt_of_le_of_ne (y.2.1.1 j) (Ne.symm h₀)))
      exact iff_of_true hh.ne' h₀
  exact ⟨hu,hs ▸ y.property.2⟩

private theorem persists (x : unionFaces D) : ∀ᶠ y : unionFaces D in 𝓝 x, support x.val ⊆ support y.val := by
  refine eventually_all.mpr fun j => ?_
  by_cases h : j ∈ support x.val
  · have hc : Continuous (fun y : unionFaces D => y.val j) := (continuous_apply j).comp continuous_subtype_val
    exact (hc.continuousAt.eventually_ne ((mem_support _).mp h)).mono fun _ hy _ => (mem_support _).mpr hy
  · exact .of_forall fun _ hj => (h hj).elim

/-- Near the center, every point has at least its support.
Open segments then stay in the face of the second endpoint. -/
theorem contracts_faces : Contracts (unionFaces D) := by
  intro x W hW
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hW (persists D x))
  let U := Metric.ball x r
  let g (z : I × ↥U) := line z.1 x.val z.2.val.val
  have hg (z : I × ↥U) : g z ∈ unionFaces D := interval_mem D x _ (hb z.2.property).2 _
  have hc : Continuous g := by
    unfold g
    simp only [space_line]
    fun_prop
  refine ⟨U,Metric.isOpen_ball,Metric.mem_ball_self hr,fun _ h => (hb h).1,⟨?_⟩⟩
  exact {
    path := ⟨fun z => ⟨g z,hg z⟩,hc.subtype_mk _⟩
    start := fun z => Subtype.ext (Cycles.Chains.line_zero _ _)
    finish := fun z => Subtype.ext (Cycles.Chains.line_one _ _)
    within := fun i z => (convex_ball x.val r) (Metric.mem_ball_self hr)
      (show z.val.val ∈ Metric.ball x.val r from z.2) (sub_nonneg.mpr i.2.2) i.2.1 (sub_add_cancel _ _) }

end SharpPeriods.RelativeBetti
