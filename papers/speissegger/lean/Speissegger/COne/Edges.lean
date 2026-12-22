module

public import Speissegger.COne.Graph
public import DulacOmin.Edges

@[expose] public section

/-!
# Uniform crossing and coincidence of monotone arcs

Adapted from DulacOmin.Edges (0BSD) to local C¹ regularity.
-/

noncomputable section
open Set Filter Topology Function Dulac Dulac.Surface DulacOmin DulacOmin.Cuts

namespace Speissegger.COne

set_option autoImplicit false

variable {V : Plane → Plane} {u : ℝ → Plane} {a b : ℝ} {Z D : Set Plane}

variable (hV : Regular V)

local notation "X₀" => ContinuousLinearMap.fst ℝ ℝ ℝ

theorem arc_sign (hu : RegularArc V u a b) (hV : Regular V)
    {c d} (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) (hcd : c < d) :
    0 < (V (u c)).1 * ((u d).1 - (u c).1) ∧ 0 < (V (u d)).1 * ((u d).1 - (u c).1) := by
  have hr : Runs V {w | (V w).1 ≠ 0} (u c) (u d) :=
    Cone.subarc hcd fun t ht => hu _ (Icc_subset_Icc hc.1 hd.2 ht)
  exact forward_sign hr (hV.continuousOn (fun _ h => h)) X₀ (fun _ h => h)

theorem arc_x_inj (hu : RegularArc V u a b) (hV : Regular V) :
    InjOn (fun t => (u t).1) (Icc a b) := by
  intro c hc d hd he
  change (u c).1 = (u d).1 at he
  rcases lt_trichotomy c d with h | h | h
  · have := (arc_sign hu hV hc hd h).1
    simp [he] at this
  · exact h
  have := (arc_sign hu hV hd hc h).1
  simp [he] at this

theorem arc_in_interval (hu : RegularArc V u a b) (hV : Regular V)
    {I : Set ℝ} (hI : I.OrdConnected) {c d} (hc : c ∈ Icc a b) (hd : d ∈ Icc a b)
    (h₁ : (u c).1 ∈ I) (h₂ : (u d).1 ∈ I) {t} (ht : t ∈ Icc c d) : (u t).1 ∈ I := by
  rcases ht.1.eq_or_lt with rfl | hl
  · exact h₁
  rcases ht.2.eq_or_lt with rfl | hr
  · exact h₂
  have hm : t ∈ Icc a b := Icc_subset_Icc hc.1 hd.2 ht
  have hp := (arc_sign hu hV hc hm hl).2
  have hq := (arc_sign hu hV hm hd hr).1
  rcases mul_pos_iff.mp hp with hp | hp <;> rcases mul_pos_iff.mp hq with hq | hq
  · exact hI.out h₁ h₂ ⟨(sub_pos.mp hp.2).le, (sub_pos.mp hq.2).le⟩
  · exact (hp.1.not_gt hq.1).elim
  · exact (hq.1.not_gt hp.1).elim
  exact hI.out h₂ h₁ ⟨(sub_neg.mp hq.2).le, (sub_neg.mp hp.2).le⟩

include hV in
theorem vertical_edge (h : ∀ p ∈ D, ∀ q ∈ D, p.1 = q.1) : Edge V Z D :=
  fun hu => .inl fun _ hp _ hq => arc_x_inj hu hV hp.1 hq.1 (h _ hp.2 _ hq.2)

/-- On a monotone arc, a second regular passage between the same endpoints
contains the entire intervening arc. -/
theorem arc_same_image (hu : RegularArc V u a b) (hV : Regular V)
    (hn : ∀ w ∈ D, (V w).1 ≠ 0) (hab : a < b) (hr : Runs V D (u a) (u b)) :
    MapsTo u (Icc a b) D := by
  obtain ⟨L, v, hL, hx, hy, hv⟩ := hr
  have H (t) (ht : t ∈ Icc 0 (min (b - a) L)) : Solution V (fun s => u (s+a)) t := by
    have hi : t+a ∈ Icc a b := ⟨by linarith [ht.1], by linarith [ht.2.trans (min_le_left ..)]⟩
    exact ⟨(hu _ hi).1.comp_add_const t a, hV _ (fun hz => (hu _ hi).2 (congrArg Prod.fst hz))⟩
  have G (t) (ht : t ∈ Icc 0 (min (b - a) L)) : Solution V v t := by
    have hi : t ∈ Icc 0 L := ⟨ht.1,ht.2.trans (min_le_right ..)⟩
    exact ⟨(hv _ hi).1,hV.regularOn hn _ (hv _ hi).2⟩
  have he := Solution.unique H G (by simpa using hx.symm)
  have hlen : b - a ≤ L := by
    by_contra! h
    have he' := he (show L ∈ Icc 0 (min (b - a) L) from ⟨hL.le, le_min h.le le_rfl⟩)
    have hl : L + a ∈ Icc a b := ⟨by linarith, by linarith⟩
    have := arc_x_inj hu hV hl (right_mem_Icc.mpr hab.le) (congrArg Prod.fst (he'.trans hy))
    linarith
  intro t ht
  have ht' : t - a ∈ Icc 0 L := ⟨sub_nonneg.mpr ht.1, (sub_le_sub_right ht.2 a).trans hlen⟩
  have h := he (show t - a ∈ Icc 0 (min (b - a) L) from
    ⟨ht'.1, le_min (sub_le_sub_right ht.2 a) ht'.2⟩)
  have he' : u t = v (t - a) := by simpa using h
  exact he'.symm ▸ (hv _ ht').2

include hV in
theorem tangent_edge (hZ : D ⊆ Z) (hn : ∀ w ∈ D, (V w).1 ≠ 0)
    (h : ∀ x ∈ D, ∀ y ∈ D, Tangency.SameLeaf V D x y) : Edge V Z D := by
  intro u a b hu
  refine .inr ⟨⟨fun c hc d hd t ht => ?_⟩, hZ⟩
  rcases (ht.1.trans ht.2).eq_or_lt with he | hlt
  · have : t = c := by linarith [ht.1, ht.2]
    exact this.symm ▸ hc
  have hs := Icc_subset_Icc hc.1.1 hd.1.2
  have hr := (runs_iff (hV.continuousOn hn) X₀ hn).mpr
    ⟨h _ hc.2 _ hd.2, (arc_sign hu hV hc.1 hd.1 hlt).1⟩
  exact ⟨hs ht, arc_same_image (fun _ hm => hu _ (hs hm)) hV hn hlt hr ht⟩

variable {I : Set ℝ} {y : ℝ → ℝ}

include hV in
theorem tangent_graph_edge (hsm : Smooth y I) (hZ : path y '' I ⊆ Z)
    (hn : ∀ z ∈ path y '' I, (V z).1 ≠ 0) (ht : ∀ t ∈ I, testDet V y t = 0) :
    Edge V Z (path y '' I) := by
  apply tangent_edge hV hZ hn
  rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht',rfl⟩
  exact graph_leaf hsm.interval (hV.continuousOn hn) hn (fun _ h => mem_image_of_mem _ h)
    (fun u hu => derivative_of_tangent (hsm.diff _ hu) (hn _ (mem_image_of_mem _ hu)) (ht _ hu)) hs ht'

include hV in
theorem transverse_graph_edge (hsm : Smooth y I) (hn : ∀ z ∈ path y '' I, (V z).1 ≠ 0)
    (ht : ∀ t ∈ I, testDet V y t ≠ 0) : Edge V Z (path y '' I) := by
  intro u a b hu
  let g := path y
  let q := fun x => det (V (g x)) (vector y x)
  have hi := hsm.interval
  have hx (x : ℝ) (_ : x ∈ I) : (g x).1 = x := rfl
  have hq : ContinuousOn q I := by
    have hg : ContinuousOn g I := fun t h => (hsm.derivative _ h).continuousAt.continuousWithinAt
    have hv := (hV.continuousOn hn).comp hg (fun _ h => mem_image_of_mem _ h)
    have hd : ContinuousOn (vector y) I := continuousOn_const.prodMk hsm.cont
    exact (hv.fst.mul hd.snd).sub (hv.snd.mul hd.fst)
  have hne {s r} (hs : s ∈ I) (hr : r ∈ I) : ¬(q s ≤ 0 ∧ 0 ≤ q r) := by
    intro hh
    obtain ⟨v, hv, hz⟩ := hi.isPreconnected.intermediate_value hs hr hq hh
    exact ht _ hv hz
  have hpos {s r} (hs : s ∈ I) (hr : r ∈ I) : 0 < q s * q r := by
    rcases lt_or_gt_of_ne (show q s ≠ 0 from ht _ hs) with hn | hp
    · exact mul_pos_of_neg_of_neg hn (lt_of_not_ge fun h => hne hs hr ⟨hn.le, h⟩)
    exact mul_pos hp (lt_of_not_ge fun h => hne hr hs ⟨h, hp.le⟩)
  let J := times u a b (g '' I)
  have meet {s} (hs : s ∈ J) : (u s).1 ∈ I ∧ g (u s).1 = u s := by
    obtain ⟨x, hh, he⟩ := hs.2
    rw [← he, hx x hh]
    exact ⟨hh, rfl⟩
  have H {c d} (hc : c ∈ J) (hd : d ∈ J) (hcd : c < d) : False := by
    let k := q (u c).1
    have hk : k ≠ 0 := ht _ (meet hc).1
    let f := fun t => k * ((g (u t).1).2 - (u t).2)
    have hx' (t) (h : t ∈ Icc c d) : (u t).1 ∈ I :=
      arc_in_interval hu hV hi hc.1 hd.1 (meet hc).1 (meet hd).1 h
    have hf (t) (h : t ∈ Icc c d) : HasDerivAt f
        (k * ((V (u t)).1 * (vector y (u t).1).2 - (V (u t)).2)) t := by
      have hd' := (hu t (Icc_subset_Icc hc.1.1 hd.1.2 h)).1
      have ha := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd'
      have hb := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd'
      have he := (hsm.derivative _ (hx' t h)).scomp t ha
      have hh := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t he
      exact (hh.sub hb).const_mul k
    have hz {s} (h : s ∈ J) : f s = 0 := by simp [f, (meet h).2]
    have hh : 0 < f d := by
      apply Cone.positive_after hcd (fun t h => (hf t h).continuousAt.continuousWithinAt) _ (hz hc).ge
      intro t h he
      have he' : g (u t).1 = u t := Prod.ext (hx _ (hx' t h))
        (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hk))
      refine ⟨_, ?_, hf t h⟩
      have hpos' : 0 < k * q (u t).1 := hpos (meet hc).1 (hx' t h)
      simpa only [q, det, he', vector, mul_one] using hpos'
    exact hh.ne' (hz hd)
  exact .inl fun _ hc _ hd => le_antisymm (le_of_not_gt (H hd hc)) (le_of_not_gt (H hc hd))

end Speissegger.COne
