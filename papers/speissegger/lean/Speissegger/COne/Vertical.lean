module

public import Speissegger.COne.Separation

@[expose] public section

/-!
# Removing the vertical interiors

In a vertical interval of zeros of the first component, a
regular trajectory stays on the same vertical line locally.
Consequently it suffices to cut at the relative rim of each
vertical zero fibre, even if the original set of turning
times includes an interval.
-/

noncomputable section
open Set Filter Topology Dulac DulacOmin.Returns

namespace Speissegger.COne

set_option autoImplicit false

variable {X : Plane → Plane} {H : Set Plane} {γ : ℝ → Plane} {a b s : ℝ}

def turning (X : Plane → Plane) : Set Plane :=
  {z | (X z).1 = 0 ∧ ¬ ∀ᶠ y in 𝓝 z.2, (X (z.1,y)).1 = 0}

theorem vertical_near (h : Segment X H γ a b) (hX : Regular X) (hs : s ∈ Icc a b)
    (hz : ∀ᶠ y in 𝓝 (γ s).2, (X ((γ s).1,y)).1 = 0) :
    ∀ᶠ u in 𝓝[Icc a b] s, (X (γ u)).1 = 0 := by
  let p := fun u : ℝ => ((γ s).1,(γ u).2)
  have hp : ContinuousAt p s := continuousAt_const.prodMk (h.deriv s hs).continuousAt.snd
  have hreg : ∀ᶠ u in 𝓝 s, X (p u) ≠ 0 :=
    hp.eventually (hX.open_nonzero.eventually_mem (h.regular s hs))
  have h0 : ∀ᶠ u in 𝓝 s, (X (p u)).1 = 0 := (h.deriv s hs).continuousAt.snd.eventually hz
  obtain ⟨l,r,hlr,hgood⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hreg.and h0)
  let S := Icc a b ∩ Ioo l r
  let Y := fun w : Plane × ℝ => (X w.1,(X (w.2,w.1.2)).1)
  have hY (w : Plane × ℝ) (h₁ : X w.1 ≠ 0) (h₂ : X (w.2,w.1.2) ≠ 0) :
      ContDiffAt ℝ 1 Y w :=
    ((hX _ h₁).comp w contDiffAt_fst).prodMk
      (((hX _ h₂).comp w (contDiffAt_snd.prodMk contDiffAt_fst.snd)).fst)
  let f := fun u => (γ u,(γ u).1)
  let g := fun u => (γ u,(γ s).1)
  have hf (u) (hu : u ∈ S) : Solution Y f u := by
    have hd := h.deriv u hu.1
    have hh : HasDerivAt (fun v => (γ v).1) (X (γ u)).1 u := by
      simpa using hd.hasFDerivAt.fst.hasDerivAt
    exact ⟨hd.prodMk hh,hY _ (h.regular _ hu.1) (h.regular _ hu.1)⟩
  have hg (u) (hu : u ∈ S) : Solution Y g u := by
    obtain ⟨hreg',h0'⟩ := hgood hu.2
    refine ⟨?_,hY _ (h.regular _ hu.1) hreg'⟩
    change HasDerivAt g (X (γ u),(X (p u)).1) u
    rw [h0']
    exact (h.deriv u hu.1).prodMk (hasDerivAt_const u (γ s).1)
  have he : EqOn f g S := Solution.uniqueOn (ordConnected_Icc.inter ordConnected_Ioo)
    hf hg ⟨hs,hlr⟩ rfl
  filter_upwards [self_mem_nhdsWithin,(isOpen_Ioo.eventually_mem hlr).filter_mono nhdsWithin_le_nhds] with u hu hi
  have hq : γ u = p u := Prod.ext (congrArg Prod.snd (he ⟨hu,hi⟩)) rfl
  rw [hq]
  exact (hgood hi).2

theorem leg_no_turn (h : Segment X H γ a b) (hX : Regular X)
    (hn : ∀ u ∈ Icc a b, γ u ∉ turning X) : Leg X H (γ a) (γ b) := by
  let S := Icc a b
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let f : S → Prop := fun u => (X (γ u)).1 = 0
  have hloc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro q
    have hk : Tendsto (fun v : S => (v : ℝ)) (𝓝 q) (𝓝[S] q.val) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨continuous_subtype_val.continuousAt,.of_forall fun v => v.property⟩
    by_cases hq : (X (γ q)).1 = 0
    · have hz : ∀ᶠ y in 𝓝 (γ q).2, (X ((γ q).1,y)).1 = 0 :=
        not_not.mp (fun he => hn _ q.property ⟨hq,he⟩)
      filter_upwards [hk.eventually (vertical_near h hX q.property hz)] with v hv
      exact propext ⟨fun _ => hq,fun _ => hv⟩
    have hc := ((hX _ (h.regular _ q.property)).continuousAt.comp (h.deriv _ q.property).continuousAt).fst
    filter_upwards [hk.eventually ((hc.eventually_ne hq).filter_mono nhdsWithin_le_nhds)] with v hv
    exact propext ⟨fun hh => (hv hh).elim,fun hh => (hq hh).elim⟩
  let q : S := ⟨a,left_mem_Icc.mpr h.lt.le⟩
  by_cases hq : f q
  · apply h.leg false
    intro u hu he
    exact h.regular u hu (Prod.ext ((hloc.apply_eq_of_preconnectedSpace q ⟨u,hu⟩).mp hq) he)
  apply h.leg true
  intro u hu he
  exact hq ((hloc.apply_eq_of_preconnectedSpace q ⟨u,hu⟩).mpr he)

end Speissegger.COne
