module

public import PeriodPureSubcover.Corners

@[expose] public section

/-! # Horizontal cohomology is unchanged by a local affine subcover -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureSubcover
open Cech AlgebraicPairs Embeddings Leray Hartshorne
variable {l k : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] {A B : Covering l K}
  {U W : Set (Index l)}
open AffineDescent Subcover
variable {p : ℕ} {V : Finset (Vertex l)}

def HCorner (A : Covering l K) (V : Finset (Vertex l)) (r : Index l) := RelativeH A (overSet V r) (excess V r)
def HCorners (A : Covering l K) (V : Finset (Vertex l)) (U : Set (Index l)) :=
  ∀ r ∈ U, Disjoint (setAt r) V → HCorner A V r

theorem solve (r : Core V U p) {x : A.cochains.Cochain} (hx : x ∈ supported A (layer V U p))
    (h : HCorner A V r.val) (hg : x ∈ A.cochains.grade k)
    (hd : A.cochains.H x ∈ supported A (layer V U (p+1))) :
    ∃ y ∈ supported A (overSet V r.val), Before A k y ∧ x-A.cochains.H y ∈ supported A (excess V r.val) := by
  let z := mask A (overSet V r.val) x
  have hz := mask_layer r hx
  have he : A.cochains.H z ∈ supported A (excess V r.val) := by
    have hp := Submodule.sub_mem _ (supp_mono (next_excess r) hd) ((excess_upper V r.val).horizontal hz)
    rwa [map_sub,sub_sub_cancel] at hp
  obtain ⟨y,hy,hb,hf⟩ := h k z (mask_supp A _ x) (mask_grade A _ k x hg) he
  exact ⟨y,hy,hb,by simpa only [z,sub_add_sub_cancel] using Submodule.add_mem _ hz hf⟩

variable {Z : Set (Index l)}

theorem RelativeH.trans (h : RelativeH A U W) (g : RelativeH A W Z) (h₁ : W ⊆ U) (h₂ : Z ⊆ W) : RelativeH A U Z := by
  intro k x hx hg hd
  obtain ⟨u,hu,he,hj⟩ := h k x hx hg (supp_mono h₂ hd)
  have hv : A.cochains.H (x-A.cochains.H u) ∈ supported A Z := by
    rwa [map_sub,A.cochains.H_squared A.cancel,sub_zero]
  obtain ⟨v,ht,hb,hz⟩ := g k _ hj (Submodule.sub_mem _ hg (before_H he)) hv
  exact ⟨u+v,Submodule.add_mem _ hu (supp_mono h₁ ht),he.add hb,by rwa [map_add,sub_add_eq_sub_sub]⟩

theorem RelativeH.acyclic (h : RelativeH A U ∅) : Horizontal A U := by
  intro k x hx hg hd
  obtain ⟨y,hy,hb,hz⟩ := h k x hx hg (by rw [hd];exact Submodule.zero_mem _)
  exact ⟨y,hy,hb,funext fun n => funext fun i => (sub_eq_zero.mp (hz n i id)).symm⟩

namespace HCorners

variable (h : HCorners A V U) (s : Upper U) (g : Splits V U)

include h s g in
theorem layer_step (p : ℕ) : RelativeH A (layer V U p) (layer V U (p+1)) := by
  intro k x hx hg hd
  choose y hy hb hz using fun r : Core V U p => solve r hx (h r.val r.2.1 r.2.2.1) hg hd
  let u := ∑ r, y r
  have hv : u ∈ supported A (layer V U p) := Submodule.sum_mem _ (fun r _ => supp_mono (over_layer s r) (hy r))
  have he : Before A k u := by
    intro n i hi
    simp only [u,Finset.sum_apply,hb _ n i hi,Finset.sum_const_zero]
  refine ⟨u,hv,he,fun n i hi => ?_⟩
  by_cases hl : i ∈ layer V U p
  swap
  · exact (Submodule.sub_mem _ hx ((layer_upper s).horizontal hv)) n i hl
  have ht : (outside V i).card = p := by
    have h₁ := hl.2
    have h₂ : ¬ p+1 ≤ (outside V i).card := fun hh => hi ⟨hl.1,hh⟩
    omega
  obtain ⟨j,hj,hw⟩ := g i hl.1
  let r : Core V U p := ⟨j,hj,hw ▸ outside_disjoint V i,hw ▸ ht⟩
  have hc : i ∉ excess V r.val := not_not.mpr hw.le
  change x n i-A.cochains.H u n i = 0
  simp only [u,map_sum,Finset.sum_apply]
  rw [Finset.sum_eq_single r]
  · exact hz r n i hc
  · intro a _ ha
    exact supp_mono (other_excess r a ha) ((over_upper _ _).horizontal (hy a)) n i hc
  simp

include h s g in
theorem all_layers (p : ℕ) : RelativeH A U (layer V U p) := by
  induction p with
  | zero =>
    rw [layer_zero]
    exact fun _ x hx _ _ => ⟨0,Submodule.zero_mem _,fun _ _ _ => rfl,by rwa [map_zero,sub_zero]⟩
  | succ p ih =>
    exact ih.trans (h.layer_step s g p) (fun _ hi => hi.1) (fun _ hi => ⟨hi.1,(Nat.le_succ _).trans hi.2⟩)

include h s g in
theorem acyclic : Horizontal A U := by
  have he := h.all_layers s g (Fintype.card (Vertex l)+1)
  rw [layer_ends] at he
  exact he.acyclic

end HCorners

theorem deleted_rows {m : ℕ} (f : Fin m → Fin l) (g : PlainOrEmpty A) (h : LocalCover A f) :
    Horizontal A (deleted f) :=
  HCorners.acyclic (fun i hi he => corner g (h i hi he).some) (Leray.upper f) (Leray.splits f)

end SharpPeriods.PureSubcover
