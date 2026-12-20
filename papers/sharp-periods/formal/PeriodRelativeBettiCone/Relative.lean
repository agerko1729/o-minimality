module

public import PeriodRelativeBettiCone.Supported

@[expose] public section

/-!
# The cone of an embedding computes the relative singular homology of its image
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Set CategoryTheory Topology Cycles.Chains

variable {X Y : TopCat.{0}} (f : C(Y,X)) {k : ℕ} {c : (send f).cone.V}

theorem cycle_sound (h : c ∈ (send f).cone.cycles k) : IsCycle (range f) k (c.1 k) := by
  cases k with
  | zero => trivial
  | succ k =>
    have ht := (inside (range f)).neg_mem (send_mem f c.2)
    rw [← Map.cone_fst h] at ht
    exact ht k

theorem boundary_sound (h : c ∈ (send f).cone.bounds k) : residue (range f) k (c.1 k) = 0 := by
  obtain ⟨t,_,rfl⟩ := h
  change residue _ _ (boundary _ _ _ + send f t.2 k) = _
  rw [map_add,residue_boundary,residue_relative _ _ (send_mem f t.2 k),add_zero]

variable (hf : IsEmbedding f)

include hf

theorem cone_lift (z : Chain X k) (h : IsCycle (range f) k z) :
    ∃ x ∈ (send f).cone.cycles k, x.1 k = z := by
  let u := here k z
  have hu := here_grade k z
  obtain ⟨v,hv,he⟩ := send_lift f hf ((singular X).lowers hu) (here_cycle h)
  have hc : (singular Y).d v = 0 := send_injective f hf (by
    rw [← (send f).commutes,he,(singular X).square,Map.zero])
  exact ⟨(u,-v),Map.cone_cycle hu (((singular Y).cycles _).neg_mem ⟨hv,hc⟩)
    (by rw [Map.neg,neg_neg,he]),here_apply k z⟩

theorem cone_kernel (h : c ∈ (send f).cone.cycles k) (he : residue (range f) k (c.1 k) = 0) :
    c ∈ (send f).cone.bounds k := by
  obtain ⟨b,hb⟩ := (residue_eq_zero_iff _).mp he
  let u := here (k+1) b
  have hu : u ∈ (singular X).grade (↑k+1) := here_grade _ b
  have ha := (singular X).lowers hu
  rw [add_sub_cancel_right] at ha
  have ht := ((singular X).grade k).sub_mem h.1.1 ha
  obtain ⟨v,hv,hv'⟩ := send_lift f hf ht (inside_at ht (by
    change c.1 k - boundary _ _ (here _ b _) ∈ _
    rwa [here_apply]))
  have hc : -(singular Y).d v = c.2 := send_injective f hf (by
    rw [Map.neg,← (send f).commutes,hv',map_sub,(singular X).square,sub_zero,Map.cone_fst h,neg_neg])
  exact ⟨(u,v),⟨hu,by simpa using hv⟩,Prod.ext (eq_sub_iff_add_eq'.mp hv') hc⟩

end SharpPeriods.Hyperdescent
