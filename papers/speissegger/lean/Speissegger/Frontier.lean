module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Boundary of a relatively compact copy of the plane

The compact remainder of an embedded plane is connected. In particular
an open spherical 2-cell has connected relative boundary. The argument
does not require a parametrization that extends to the boundary.
-/

@[expose] public section
noncomputable section

open Set Filter Function Topology
namespace Speissegger.Frontier

variable {X : Type*} [TopologicalSpace X] [T2Space X]

lemma nested (K : ℕ → Set X) (hm : Antitone K) (hc : ∀ i, IsCompact (K i))
    (hn : ∀ i, IsConnected (K i)) : IsConnected (⋂ i, K i) := by
  have hd : Directed (· ⊇ ·) K := fun i j =>
    ⟨max i j,hm (le_max_left _ _),hm (le_max_right _ _)⟩
  have hf := fun i => (hc i).isClosed
  have hh := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hd
    (fun i => (hn i).1) hc hf
  refine ⟨hh,isPreconnected_closed_iff.mpr ?_⟩
  let T := ⋂ i, K i
  have hT : IsCompact T := (hc 0).of_isClosed_subset (isClosed_iInter hf) (iInter_subset K 0)
  intro u v hu hv hs hsu hsv
  by_contra he
  have he' : Disjoint (T ∩ u) (T ∩ v) := Set.disjoint_left.mpr
    fun x h h' => he ⟨x,h.1,h.2,h'.2⟩
  obtain ⟨a,b,ha,hb,hau,hbv,hab⟩ := SeparatedNhds.of_isCompact_isCompact
    (hT.inter_right hu) (hT.inter_right hv) he'
  have hcov : T ⊆ a ∪ b := by
    intro x hx
    rcases hs hx with h | h
    · exact .inl (hau ⟨hx,h⟩)
    exact .inr (hbv ⟨hx,h⟩)
  obtain ⟨i,hi⟩ := exists_subset_nhds_of_isCompact' hd hc hf
    (mem_nhdsSet_iff_exists.mpr ⟨a∪b,ha.union hb,hcov,Subset.rfl⟩)
  obtain ⟨x,hx⟩ := hsu
  obtain ⟨y,hy⟩ := hsv
  obtain ⟨q,_,hqa,hqb⟩ := (hn i).2 a b ha hb hi
    ⟨x,mem_iInter.mp hx.1 i,hau hx⟩ ⟨y,mem_iInter.mp hy.1 i,hbv hy⟩
  exact Set.disjoint_left.mp hab hqa hqb

private abbrev P := ℝ × ℝ

private def outer (r : ℝ) : Set P := {x | r ≤ ‖x‖}

private lemma outer_connected (r : ℝ) (hr : 0 < r) : IsConnected (outer r) := by
  let f := fun z : ℝ × P => z.1 • z.2
  let Q := Metric.sphere (0:P) 1
  have hs : IsConnected Q :=
    isConnected_sphere (by simp [P,rank_prod]; norm_num) (0:P) zero_le_one
  have he : outer r = f '' (Ici r ×ˢ Q) := by
    ext x
    constructor
    · intro hx
      have hn := hr.trans_le hx
      refine ⟨(‖x‖, ‖x‖⁻¹ • x),⟨hx,?_⟩,?_⟩
      · change ‖x‖⁻¹ • x ∈ Metric.sphere (0:P) 1
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)]
        exact inv_mul_cancel₀ hn.ne'
      exact smul_inv_smul₀ hn.ne' x
    rintro ⟨⟨t,z⟩,⟨ht,hz⟩,rfl⟩
    change r ≤ ‖t • z‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hr.trans_le ht),mem_sphere_zero_iff_norm.mp hz,mul_one]
    exact ht
  rw [he]
  exact (isConnected_Ici.prod hs).image f (continuous_fst.smul continuous_snd).continuousOn

theorem compact_remainder {s : Set X} (e : (ℝ × ℝ) ≃ₜ s) (hs : IsCompact (closure s)) :
    IsCompact (closure s \ s) ∧ IsConnected (closure s \ s) := by
  let f := fun x : P => (e x : X)
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
  have him : range f = s := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact (e y).property
    intro hx
    exact ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  let r := fun n : ℕ => (n:ℝ) + 1
  let K := fun n => closure (f '' outer (r n))
  have hsub (n) : K n ⊆ closure s := closure_mono ((image_subset_range _ _).trans him.subset)
  have hm : Antitone K := by
    intro i j hij
    apply closure_mono
    apply image_mono
    have hr : r i ≤ r j := add_le_add_left (Nat.cast_le.mpr hij) 1
    exact fun z hz => hr.trans hz
  have hc (n) : IsCompact (K n) := hs.of_isClosed_subset isClosed_closure (hsub n)
  have hn (n) : IsConnected (K n) :=
    ((outer_connected (r n) (by unfold r; positivity)).image f hf.continuous.continuousOn).closure
  have he : closure s \ s = ⋂ n, K n := by
    ext x
    constructor
    · rintro ⟨hx,hx'⟩
      refine mem_iInter.mpr fun n => ?_
      let B := f '' Metric.closedBall (0:P) (r n)
      have hB : IsClosed B := ((isCompact_closedBall _ _).image hf.continuous).isClosed
      have hBK : s ⊆ B ∪ K n := by
        rintro y hy
        obtain ⟨z,rfl⟩ := him.symm ▸ hy
        rcases le_total ‖z‖ (r n) with h | h
        · exact .inl ⟨z,mem_closedBall_zero_iff.mpr h,rfl⟩
        exact .inr (subset_closure ⟨z,h,rfl⟩)
      rcases closure_minimal hBK (hB.union isClosed_closure) hx with ⟨z,_,he⟩ | hi
      · exact (hx' (him ▸ mem_range.mpr ⟨z,he⟩)).elim
      exact hi
    intro hx
    refine ⟨hsub 0 (mem_iInter.mp hx 0),?_⟩
    intro hy
    obtain ⟨z,rfl⟩ := him.symm ▸ hy
    obtain ⟨n,hn⟩ := exists_nat_gt ‖z‖
    have ho : IsClosed (outer (r n)) := isClosed_le continuous_const continuous_norm
    have hz : z ∈ f ⁻¹' closure (f '' outer (r n)) := mem_iInter.mp hx n
    rw [← hf.closure_eq_preimage_closure_image,ho.closure_eq] at hz
    exact (not_le_of_gt (hn.trans (lt_add_one _))) hz
  rw [he]
  exact ⟨(hc 0).of_isClosed_subset (isClosed_iInter fun _ => isClosed_closure) (iInter_subset _ 0),
    nested K hm hc hn⟩

theorem remainder {s : Set X} (e : (ℝ × ℝ) ≃ₜ s) (hs : IsCompact (closure s)) :
    IsConnected (closure s \ s) := (compact_remainder e hs).2

theorem plane [CompactSpace X] (s : Set X) (h : IsOpen s) (e : (ℝ × ℝ) ≃ₜ s) :
    IsConnected (frontier s) := by
  rw [frontier,h.interior_eq]
  exact remainder e isClosed_closure.isCompact

end Speissegger.Frontier
