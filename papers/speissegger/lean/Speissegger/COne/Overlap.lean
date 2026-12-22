module

public import Speissegger.COne.Leaf
public import Speissegger.COne.Cutoff

@[expose] public section

/-!
# Passage inside the terminal certificate's own open set

The certificate can use a different open set from the analytic
phase patch. A monotone passage inside the patch is an initial
subarc of any passage with the same endpoints. Regularity is only
needed on this first trajectory.
-/

noncomputable section
open Set Filter Topology Dulac Dulac.Surface DulacOmin

namespace Speissegger.COne

set_option autoImplicit false

variable {V : Plane → Plane} {f g : ℝ → Plane} {S : Set ℝ} {a : ℝ}

theorem partially_unique (hV : Regular V) (hS : S.OrdConnected)
    (hf : ∀ t ∈ S, HasDerivAt f (V (f t)) t ∧ V (f t) ≠ 0)
    (hg : ∀ t ∈ S, HasDerivAt g (V (g t)) t) (ha : a ∈ S)
    (h : f a = g a) : EqOn f g S := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS.isPreconnected
  let F := fun q : S => f q = g q
  have hc : IsLocallyConstant F := by
    apply (IsLocallyConstant.iff_eventually_eq F).mpr
    intro q
    have hf' := (hf _ q.property).1.continuousAt
    have hg' := (hg _ q.property).continuousAt
    have hv : Tendsto (fun t : S => (t : ℝ)) (𝓝 q) (𝓝 (q : ℝ)) := continuous_subtype_val.continuousAt
    by_cases he : f q = g q
    · have hn : V (g q) ≠ 0 := he ▸ (hf _ q.property).2
      have hne : ∀ᶠ t in 𝓝 (q : ℝ), V (g t) ≠ 0 := hg'.eventually (hV.open_nonzero.eventually_mem hn)
      obtain ⟨u,v,huv,hreg⟩ := mem_nhds_iff_exists_Ioo_subset.mp hne
      have he' : EqOn f g (S ∩ Ioo u v) := by
        apply Solution.uniqueOn (X := V) (hS.inter ordConnected_Ioo) _ _ ⟨q.property,huv⟩ he
        · exact fun t ht => ⟨(hf _ ht.1).1,hV _ (hf _ ht.1).2⟩
        exact fun t ht => ⟨hg _ ht.1,hV _ (hreg ht.2)⟩
      filter_upwards [hv.eventually (isOpen_Ioo.eventually_mem huv)] with t ht
      exact propext ⟨fun _ => he,fun _ => he' ⟨t.property,ht⟩⟩
    have hn := (hf'.sub hg').eventually_ne (sub_ne_zero.mpr he)
    filter_upwards [hv.eventually hn] with t ht
    exact propext ⟨fun hh => (ht (sub_eq_zero.mpr hh)).elim,fun hh => (he hh).elim⟩
  exact fun t ht => (hc.apply_eq_of_preconnectedSpace ⟨a,ha⟩ ⟨t,ht⟩).mp h

theorem intersection_run (hV : Regular V) {U W : Set Plane} {x y : Plane}
    (hn : ∀ z ∈ U, (V z).1 ≠ 0) (h : Runs V U x y) (k : Runs V W x y) :
    Runs V (U ∩ W) x y := by
  obtain ⟨T,u,hT,hx,hy,hu⟩ := h
  obtain ⟨L,v,hL,hx',hy',hv⟩ := k
  have he : EqOn u v (Icc 0 (min T L)) := by
    apply partially_unique hV ordConnected_Icc _ _ (left_mem_Icc.mpr (le_min hT.le hL.le)) (hx.trans hx'.symm)
    · intro t ht
      obtain ⟨hd,hm⟩ := hu _ ⟨ht.1,ht.2.trans (min_le_left ..)⟩
      exact ⟨hd,fun hz => hn _ hm (congrArg Prod.fst hz)⟩
    exact fun t ht => (hv _ ⟨ht.1,ht.2.trans (min_le_right ..)⟩).1
  have hlen : T ≤ L := by
    by_contra! ht
    have heq : u L = u T := (he ⟨hL.le,le_min ht.le le_rfl⟩).trans (hy'.trans hy.symm)
    have hr : Runs V U (u L) (u T) := Cone.subarc ht (fun t hi => hu t ⟨hL.le.trans hi.1,hi.2⟩)
    have hp := (forward_sign hr (hV.continuousOn hn) (ContinuousLinearMap.fst ℝ ℝ ℝ) hn).1
    simp [heq] at hp
  rw [min_eq_left hlen] at he
  refine ⟨T,u,hT,hx,hy,fun t ht => ⟨(hu _ ht).1,(hu _ ht).2,?_⟩⟩
  rw [he ht]
  exact (hv _ ⟨ht.1,ht.2.trans hlen⟩).2

end Speissegger.COne
