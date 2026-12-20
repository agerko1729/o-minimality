module

public import PeriodRelativeBetti.Affine

@[expose] public section

/-!
# Neighborhoods contracting compatibly with a specified subspace
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set Filter unitInterval Cycles.Transport.Flags Cycles.Chains
open scoped Topology Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

structure Adapted (Z : Set X) (x : X) (U : Set X) extends Contraction x U where
  relative : ∀ t z, z.val ∈ Z → path (t,z) ∈ Z

def BasisAt (Z : Set X) (x : X) :=
  ∀ W ∈ 𝓝 x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ Nonempty (Adapted Z x U)

def Basis (Z : Set X) := ∀ x, BasisAt Z x

theorem BasisAt.map {Z : Set X} {T : Set Y} {x : X} (h : BasisAt Z x)
    {f : X → Y} (hf : Topology.IsOpenEmbedding f) (he : ∀ y, y ∈ Z ↔ f y ∈ T) :
    BasisAt T (f x) := by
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
    within := fun i z => mem_image_of_mem _ (K.within i (g z))
    relative := fun i z hz => (he _).mp (K.relative i _ ((he _).mpr ((eq z).symm ▸ hz))) }

theorem Basis.homeo {Z : Set X} {T : Set Y} (h : Basis Z) (e : X ≃ₜ Y) (he : ∀ y, y ∈ Z ↔ e y ∈ T) :
    Basis T := by
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  exact (h x).map e.isOpenEmbedding he

variable {V : Type} [Fintype V] (D E : Set (Face V))

private theorem segment_mem (x y : V → ℝ) (hx : x ∈ unionFaces D) (hy : y ∈ unionFaces D)
    (h : support x ⊆ support y) (t : I) : line t x y ∈ unionFaces D := by
  by_cases ht : t = 0
  · simpa [ht] using hx
  have he : support (line t x y) = support y := by
    ext j
    simp only [mem_support]
    constructor
    · intro hj hn
      have hh : x j = 0 := not_ne_iff.mp (fun hp => (mem_support _).mp (h ((mem_support _).mpr hp)) hn)
      exact hj (by simp [space_line,hh,hn])
    · intro hn
      have hp : 0 < t.val := lt_of_le_of_ne t.2.1 (fun he => ht (Subtype.ext he.symm))
      exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.2.2) (hx.1.1 j))
        (mul_pos hp (lt_of_le_of_ne (hy.1.1 j) hn.symm))).ne'
  exact ⟨mix_mem t hx.1 hy.1,he ▸ hy.2⟩

/-- At a point of the relative union of faces the same straight
segments stay in that union whenever the second endpoint belongs to it. -/
theorem faces_at (x : unionFaces D) (hx : x.val ∈ unionFaces E) :
    BasisAt {y : unionFaces D | y.val ∈ unionFaces E} x := by
  intro W hW
  have hp : ∀ᶠ y : unionFaces D in 𝓝 x, support x.val ⊆ support y.val := by
    refine eventually_all.mpr fun j => ?_
    by_cases h : j ∈ support x.val
    · have hc : Continuous (fun y : unionFaces D => y.val j) := (continuous_apply j).comp continuous_subtype_val
      exact (hc.continuousAt.eventually_ne ((mem_support _).mp h)).mono fun _ hy _ => (mem_support _).mpr hy
    · exact .of_forall fun _ hj => (h hj).elim
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hW hp)
  let U := Metric.ball x r
  let g (z : I × ↥U) := line z.1 x.val z.2.val.val
  have hg (z : I × ↥U) : g z ∈ unionFaces D := segment_mem D _ _ x.2 z.2.val.2 (hb z.2.property).2 _
  have hc : Continuous g := by unfold g; simp only [space_line]; fun_prop
  refine ⟨U,Metric.isOpen_ball,Metric.mem_ball_self hr,fun _ h => (hb h).1,⟨?_⟩⟩
  exact {
    path := ⟨fun z => ⟨g z,hg z⟩,hc.subtype_mk _⟩
    start := fun z => Subtype.ext (line_zero _ _)
    finish := fun z => Subtype.ext (line_one _ _)
    within := fun t z => (convex_ball x.val r) (Metric.mem_ball_self hr)
      z.property (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)
    relative := fun t z hz => segment_mem E _ _ hx hz (hb z.2).2 t }

theorem outside {Z : Set X} (h : IsClosed Z) {x : X} (hx : x ∉ Z) (hc : ContractsAt x) : BasisAt Z x := by
  intro W hW
  obtain ⟨U,ho,hx,hu,⟨k⟩⟩ := hc _ (inter_mem hW (h.isOpen_compl.mem_nhds hx))
  exact ⟨U,ho,hx,fun _ hy => (hu hy).1,⟨⟨k,fun _ z hz => ((hu z.2).2 hz).elim⟩⟩⟩

end SharpPeriods.RelativeBetti.Image
