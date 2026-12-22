import RolleComparison
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Maximal graphs of the regular part of a plane algebraic curve

Local implicit graphs that meet agree over their common interval. Glue all
graphs through a point to obtain a maximal one. It is relatively closed on
the regular locus, since the local implicit chart at a regular limit point
meets the maximal graph. In a closed disk with |Q_y| ≥ ε > 0 the truncated
graph is therefore compact. Both extrema of the first coordinate are on the
cutting curves, avoiding any assumptions about limits at the ends.
-/

noncomputable section

namespace LegendreGraphs

open PlaneBezout LegendreComparison MvPolynomial Set Filter Topology
open scoped ContDiff

/-- One graph on a nonempty open interval. -/
structure Arc (Q : Poly) where
  I : Set ℝ
  y : ℝ → ℝ
  nonempty : I.Nonempty
  domain : IsOpen I
  interval : I.OrdConnected
  dy : ∀ x ∈ I, DifferentiableAt ℝ y x
  lies : ∀ x ∈ I, value y Q x = 0
  vertical : ∀ x ∈ I, value y (pderiv 1 Q) x ≠ 0

variable {Q : Poly}

/-- Normalize the unused values so that graph equality gives arc equality. -/
def MaxArc (Q : Poly) :=
  {a : Arc Q // (∀ x ∉ a.I, a.y x = 0) ∧
    ∀ (b : Arc Q) (x : ℝ), x ∈ a.I → x ∈ b.I → a.y x = b.y x → b.I ⊆ a.I}

private def ev (Q : Poly) (z : ℝ × ℝ) := eval ![z.1, z.2] Q

private theorem analytic (Q : Poly) (z : ℝ × ℝ) : AnalyticAt ℝ (ev Q) z := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have he : ev (C a) = fun _ => a := by ext; simp [ev]
    rw [he]
    exact analyticAt_const
  | add f g hf hg =>
    have he : ev (f + g) = ev f + ev g := by ext; simp [ev]
    rw [he]
    exact hf.add hg
  | mul_X f i hf =>
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · have he : ev (f * X 0) = ev f * Prod.fst := by ext; simp [ev]
      rw [he]
      exact hf.mul analyticAt_fst
    · have he : ev (f * X 1) = ev f * Prod.snd := by ext; simp [ev]
      rw [he]
      exact hf.mul analyticAt_snd

private theorem vertical (Q : Poly) (x y : ℝ) :
    HasDerivAt (fun w => ev Q (x,w)) (ev (pderiv 1 Q) (x,y)) y := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa [ev] using hasDerivAt_const y a
  | add f g hf hg => simpa [ev] using hf.fun_add hg
  | mul_X f i hf =>
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simpa [ev, pderiv_X, mul_comm] using hf.mul_const x
    · simpa [ev, pderiv_X, add_comm, mul_comm] using hf.fun_mul (hasDerivAt_id' y)

private theorem implicit_chart {x y : ℝ}
    (h : ev Q (x,y) = 0) (hv : ev (pderiv 1 Q) (x,y) ≠ 0) :
    ∃ f : ℝ → ℝ, f x = y ∧ AnalyticAt ℝ f x ∧
      (∀ᶠ t in 𝓝 x, ev Q (t, f t) = 0) ∧
      (∀ᶠ z in 𝓝 (x,y), ev Q z = 0 → f z.1 = z.2) := by
  have ha := analytic Q (x,y)
  let L := fderiv ℝ (ev Q) (x,y) ∘L .inr ℝ ℝ ℝ
  have hL : L 1 = ev (pderiv 1 Q) (x,y) := by
    have hp : HasDerivAt (fun t : ℝ => (x,t)) (0,1) y :=
      HasDerivAt.prodMk (hasDerivAt_const y x) (hasDerivAt_id' y)
    exact (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq y hp rfl).unique
      (vertical Q x y)
  have hi : Function.Injective L := by
    have he (w : ℝ) : L w = w * L 1 := by simpa using L.map_smul w 1
    intro u v huv
    rw [he u, he v] at huv
    exact mul_right_cancel₀ (hL.symm ▸ hv) huv
  have hinv : L.IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hi).toContinuousLinearEquiv, rfl⟩
  have hc := ha.contDiffAt (n := ω)
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  refine ⟨hc.implicitFunction hn hinv, hc.implicitFunction_apply_self hn hinv,
    (hc.contDiffAt_implicitFunction hn hinv).analyticAt, ?_, ?_⟩
  · simpa only [h] using hc.eventually_apply_implicitFunction hn hinv
  filter_upwards [hc.eventually_apply_eq_iff_implicitFunction hn hinv] with z hz hq
  exact hz.mp (hq.trans h.symm)

private theorem chart {x y : ℝ} (h : ev Q (x,y) = 0) (hv : ev (pderiv 1 Q) (x,y) ≠ 0) :
    ∃ a : Arc Q, x ∈ a.I ∧ a.y x = y ∧
      (∀ᶠ z in 𝓝 (x,y), ev Q z = 0 → z.1 ∈ a.I ∧ a.y z.1 = z.2) := by
  obtain ⟨f, hf, ha, hz, hu⟩ := implicit_chart h hv
  have ht : Tendsto (fun t => (t, f t)) (𝓝 x) (𝓝 (x,y)) := by
    rw [← hf]
    exact continuousAt_id.prodMk ha.continuousAt
  have hnear : ∀ᶠ t in 𝓝 x,
      DifferentiableAt ℝ f t ∧ ev Q (t, f t) = 0 ∧ ev (pderiv 1 Q) (t, f t) ≠ 0 := by
    filter_upwards [ha.eventually_analyticAt, hz,
      ht.eventually ((analytic _ _).continuousAt.eventually_ne hv)] with t hd hq hv'
    exact ⟨hd.differentiableAt, hq, hv'⟩
  obtain ⟨l, r, hx, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
  let a : Arc Q := ⟨Ioo l r, f, ⟨x, hx⟩, isOpen_Ioo, ordConnected_Ioo,
    fun _ ht => (hsub ht).1, fun _ ht => (hsub ht).2.1, fun _ ht => (hsub ht).2.2⟩
  refine ⟨a, hx, hf, ?_⟩
  filter_upwards [continuousAt_fst.eventually (isOpen_Ioo.mem_nhds hx), hu] with z hI hu' hq
  exact ⟨hI, hu' hq⟩

private theorem matches_chart {x y : ℝ} {f : ℝ → ℝ}
    (h : ∀ᶠ z in 𝓝 (x,y), ev Q z = 0 → f z.1 = z.2)
    (a : Arc Q) (hx : x ∈ a.I) (hy : a.y x = y) : f =ᶠ[𝓝 x] a.y := by
  have ht : Tendsto (fun t => (t, a.y t)) (𝓝 x) (𝓝 (x,y)) := by
    rw [← hy]
    exact continuousAt_id.prodMk (a.dy x hx).continuousAt
  filter_upwards [ht.eventually h, a.domain.mem_nhds hx] with t he hI
  exact he (a.lies t hI)

theorem Arc.analytic (a : Arc Q) : AnalyticOnNhd ℝ a.y a.I := by
  intro x hx
  obtain ⟨f, _, ha, _, hu⟩ := implicit_chart (a.lies x hx) (a.vertical x hx)
  exact ha.congr (matches_chart hu a hx rfl)

private theorem overlap {a b : Arc Q} {x : ℝ} (ha : x ∈ a.I) (hb : x ∈ b.I)
    (he : a.y x = b.y x) : EqOn a.y b.y (a.I ∩ b.I) := by
  obtain ⟨f, _, _, _, hu⟩ := implicit_chart (a.lies x ha) (a.vertical x ha)
  have hh := (matches_chart hu a ha rfl).symm.trans (matches_chart hu b hb he.symm)
  exact (a.analytic.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (b.analytic.mono inter_subset_right) (a.interval.inter b.interval).isPreconnected
    ⟨ha, hb⟩ hh
/-- Glue *all* the graphs through one marked point. Their domains together
form an interval and any two candidate values there coincide. -/
private theorem glue (a : Arc Q) {x : ℝ} (hx : x ∈ a.I) :
    ∃ b : Arc Q, (∀ t ∉ b.I, b.y t = 0) ∧
      ∀ c : Arc Q, x ∈ c.I → c.y x = a.y x → c.I ⊆ b.I ∧ EqOn c.y b.y c.I := by
  classical
  let I := {t : ℝ | ∃ c : Arc Q, x ∈ c.I ∧ c.y x = a.y x ∧ t ∈ c.I}
  let f (t : ℝ) := if h : t ∈ I then h.choose.y t else 0
  have hi (c : Arc Q) (hc : x ∈ c.I) (he : c.y x = a.y x) : c.I ⊆ I :=
    fun _ ht => ⟨c, hc, he, ht⟩
  have hf (c : Arc Q) (hc : x ∈ c.I) (he : c.y x = a.y x) : EqOn c.y f c.I := by
    intro t ht
    have h := hi c hc he ht
    simp only [f, dite_eq_left h]
    obtain ⟨hc', he', ht'⟩ := h.choose_spec
    exact overlap hc hc' (he.trans he'.symm) ⟨ht, ht'⟩
  have hop : IsOpen I := isOpen_iff_mem_nhds.mpr (by
    rintro t ⟨c, hc, he, ht⟩
    exact mem_of_superset (c.domain.mem_nhds ht) (hi c hc he))
  have hcI : I.OrdConnected := by
    constructor
    rintro s ⟨b, hb, he, hs⟩ t ⟨c, hc, he', ht⟩ u ⟨hsu, hut⟩
    rcases le_total u x with hux | hxu
    · exact hi b hb he (b.interval.out hs hb ⟨hsu, hux⟩)
    · exact hi c hc he' (c.interval.out hc ht ⟨hxu, hut⟩)
  have hd : ∀ t ∈ I, DifferentiableAt ℝ f t := by
    rintro t ⟨c, hc, he, ht⟩
    have hg : f =ᶠ[𝓝 t] c.y :=
      mem_of_superset (c.domain.mem_nhds ht) fun z hz => (hf c hc he hz).symm
    exact (c.dy t ht).congr_of_eventuallyEq hg
  have hz : ∀ t ∈ I, value f Q t = 0 := by
    rintro t ⟨c, hc, he, ht⟩
    simpa only [value, xy, hf c hc he ht] using c.lies t ht
  have hv : ∀ t ∈ I, value f (pderiv 1 Q) t ≠ 0 := by
    rintro t ⟨c, hc, he, ht⟩
    simpa only [value, xy, hf c hc he ht] using c.vertical t ht
  let b : Arc Q := ⟨I, f, ⟨x, hi a hx rfl hx⟩, hop, hcI, hd, hz, hv⟩
  exact ⟨b, fun _ ht => dite_eq_right ht, fun c hc he => ⟨hi c hc he, hf c hc he⟩⟩

/-- Every regular point belongs to a maximal graph. -/
theorem cover {x y : ℝ} (hq : eval ![x,y] Q = 0) (hy : eval ![x,y] (pderiv 1 Q) ≠ 0) :
    ∃ a : MaxArc Q, x ∈ a.val.I ∧ a.val.y x = y := by
  obtain ⟨a, hx, he, _⟩ := chart hq hy
  obtain ⟨b, hb, h⟩ := glue a hx
  obtain ⟨hI, hf⟩ := h a hx rfl
  have hm (c : Arc Q) (z : ℝ) (hzb : z ∈ b.I) (hzc : z ∈ c.I) (hz : b.y z = c.y z) :
      c.I ⊆ b.I := by
    obtain ⟨e, _, h'⟩ := glue b hzb
    obtain ⟨hI', hf'⟩ := h' b hzb rfl
    have hx' := hI hx
    exact (h' c hzc hz.symm).1.trans (h e (hI' hx') ((hf hx).trans (hf' hx')).symm).1
  exact ⟨⟨b, hb, hm⟩, hI hx, (hf hx).symm.trans he⟩

/-- Maximal graphs are pairwise disjoint in the plane. -/
theorem unique {a b : MaxArc Q} {x : ℝ}
    (ha : x ∈ a.val.I) (hb : x ∈ b.val.I) (he : a.val.y x = b.val.y x) : a = b := by
  have hI := Subset.antisymm (b.property.2 _ _ hb ha he.symm) (a.property.2 _ _ ha hb he)
  have hf : a.val.y = b.val.y := by
    funext t
    by_cases ht : t ∈ a.val.I
    · exact overlap ha hb he ⟨ht, hI ▸ ht⟩
    · exact (a.property.1 t ht).trans (b.property.1 t (hI ▸ ht)).symm
  have ext_arc (a b : Arc Q) (hI : a.I = b.I) (hf : a.y = b.y) : a = b := by
    cases a
    cases b
    cases hI
    cases hf
    rfl
  exact Subtype.ext (ext_arc _ _ hI hf)

private def height (Q : Poly) (z : ℝ × ℝ) := |ev (pderiv 1 Q) z|
private def radiusSq (z : ℝ × ℝ) := z.1^2 + z.2^2

private theorem continuous_ev (Q : Poly) : Continuous (ev Q) :=
  continuous_iff_continuousAt.mpr fun z => (analytic Q z).continuousAt

private theorem continuous_height (Q : Poly) : Continuous (height Q) :=
  (continuous_ev _).abs

private theorem continuous_radiusSq : Continuous radiusSq :=
  (continuous_fst.pow 2).add (continuous_snd.pow 2)

/-- The actual image of an arc in the test plane. -/
def graph (a : Arc Q) : Set (ℝ × ℝ) := {z | z.1 ∈ a.I ∧ a.y z.1 = z.2}

private theorem graph_zero {a : Arc Q} {z : ℝ × ℝ} (hz : z ∈ graph a) : ev Q z = 0 := by
  simpa only [ev, value, xy, hz.2] using a.lies z.1 hz.1

/-- A regular limit point lies on the maximal graph. -/
private theorem mem_of_regular_limit (a : MaxArc Q) {z : ℝ × ℝ}
    (h : z ∈ closure (graph a.val)) (hv : 0 < height Q z) : z ∈ graph a.val := by
  have hz : ev Q z = 0 :=
    closure_minimal (fun _ hw => graph_zero hw)
      (isClosed_eq (continuous_ev Q) continuous_const) h
  obtain ⟨b, hzb, he, hu⟩ := chart hz (abs_pos.mp hv)
  obtain ⟨w, hw, hwa⟩ := mem_closure_iff_nhds.mp h _ hu
  obtain ⟨hwb, he'⟩ := hw (graph_zero hwa)
  have hmeet := hwa.2.trans he'.symm
  have hza := a.property.2 b _ hwa.1 hwb hmeet hzb
  exact ⟨hza, (overlap hwa.1 hwb hmeet ⟨hza, hzb⟩).trans he⟩

/-- The locus where the ordinate is locally a function of the abscissa. -/
def regularLocus (Q : Poly) : Set (ℝ × ℝ) :=
  {z | eval ![z.1,z.2] Q = 0 ∧ eval ![z.1,z.2] (pderiv 1 Q) ≠ 0}

private theorem graph_regular (a : Arc Q) : graph a ⊆ regularLocus Q := by
  rintro ⟨x,y⟩ ⟨hx, he⟩
  change a.y x = y at he
  subst y
  exact ⟨a.lies _ hx, a.vertical _ hx⟩

private theorem graph_preconnected (a : Arc Q) : IsPreconnected (graph a) := by
  have h : graph a = (fun x => (x, a.y x)) '' a.I := by
    ext z
    constructor
    · exact fun hz => ⟨z.1, hz.1, Prod.ext rfl hz.2⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, rfl⟩
  rw [h]
  exact a.interval.isPreconnected.image _ fun x hx =>
    (continuousAt_id.prodMk (a.dy x hx).continuousAt).continuousWithinAt

/-- Every regular component is one maximal graph. -/
theorem graph_eq_component (a : MaxArc Q) {z : ℝ × ℝ} (hz : z ∈ graph a.val) :
    graph a.val = connectedComponentIn (regularLocus Q) z := by
  refine ((graph_preconnected a.val).subset_connectedComponentIn hz (graph_regular a.val)).antisymm ?_
  -- These ambient open sets separate the graph from the other regular points.
  let U := interior {w | w ∈ regularLocus Q → w ∈ graph a.val}
  let V := (closure (graph a.val))ᶜ
  have hU : graph a.val ⊆ U := by
    intro w hw
    obtain ⟨b, hb, he, hu⟩ := chart (graph_regular _ hw).1 (graph_regular _ hw).2
    have hmeet := hw.2.trans he.symm
    have hsub := a.property.2 b _ hw.1 hb hmeet
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hu] with t ht hreg
    obtain ⟨htb, he'⟩ := ht hreg.1
    exact ⟨hsub htb, (overlap hw.1 hb hmeet ⟨hsub htb, htb⟩).trans he'⟩
  have hV {w} (hw : w ∈ regularLocus Q) (hn : w ∉ graph a.val) : w ∈ V :=
    fun hc => hn (mem_of_regular_limit a hc (abs_pos.mpr hw.2))
  let C := connectedComponentIn (regularLocus Q) z
  have hC : C ⊆ regularLocus Q := connectedComponentIn_subset _ _
  have hcover : C ⊆ U ∪ V := by
    intro w hw
    by_cases hg : w ∈ graph a.val
    · exact Or.inl (hU hg)
    · exact Or.inr (hV (hC hw) hg)
  intro w hw
  by_contra hn
  obtain ⟨t, ht, htu, htv⟩ := isPreconnected_connectedComponentIn
    U V isOpen_interior isClosed_closure.isOpen_compl hcover
    ⟨z, mem_connectedComponentIn (graph_regular _ hz), hU hz⟩ ⟨w, hw, hV (hC hw) hn⟩
  exact htv (subset_closure (interior_subset htu (hC ht)))

/-- Each point of the regular locus specifies exactly one maximal analytic graph. -/
def Components : Prop :=
  ∀ (Q : Poly) (z : ℝ × ℝ), z ∈ regularLocus Q → ∃! a : MaxArc Q,
    AnalyticOnNhd ℝ a.val.y a.val.I ∧ graph a.val = connectedComponentIn (regularLocus Q) z

theorem components : Components := by
  intro Q z hz
  obtain ⟨a, hx, hy⟩ := cover hz.1 hz.2
  refine ⟨a, ⟨a.val.analytic, graph_eq_component a ⟨hx, hy⟩⟩, ?_⟩
  intro b hb
  have he : z ∈ graph b.val := hb.2.symm ▸ mem_connectedComponentIn hz
  exact unique he.1 hx (he.2.trans hy.symm)

/-- info: 'LegendreGraphs.components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms components

private def disk (R : ℝ) := {z : ℝ × ℝ | radiusSq z ≤ R}

private theorem compact_disk (R : ℝ) : IsCompact (disk R) := by
  let B := Icc (-(R+1)) (R+1)
  have hs : disk R ⊆ B ×ˢ B := by
    rintro ⟨x,y⟩ h
    change x^2 + y^2 ≤ R at h
    have bound (t : ℝ) (ht : t^2 ≤ R) : t ∈ B := by
      constructor <;> nlinarith [sq_nonneg (t+1), sq_nonneg (t-1)]
    exact ⟨bound x (by linarith [sq_nonneg y]), bound y (by linarith [sq_nonneg x])⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (isClosed_le continuous_radiusSq continuous_const) hs

private def truncated (a : MaxArc Q) (ε R : ℝ) :=
  {x ∈ a.val.I | ε ≤ height Q (x, a.val.y x) ∧ radiusSq (x, a.val.y x) ≤ R}

private theorem compact_truncated (a : MaxArc Q) {ε R : ℝ} (he : 0 < ε) :
    IsCompact (truncated a ε R) := by
  let T := disk R ∩ (closure (graph a.val) ∩ {z | ε ≤ height Q z})
  have hc : IsCompact T := (compact_disk R).inter_right
    (isClosed_closure.inter (isClosed_le continuous_const (continuous_height Q)))
  have hi : truncated a ε R = Prod.fst '' T := by
    ext x
    constructor
    · rintro ⟨hx, hv, hr⟩
      exact ⟨(x, a.val.y x), ⟨hr, subset_closure ⟨hx, rfl⟩, hv⟩, rfl⟩
    rintro ⟨z, ⟨hr, hz, hv⟩, rfl⟩
    obtain ⟨hx, he'⟩ := mem_of_regular_limit a hz (he.trans_le hv)
    change z.1 ∈ a.val.I ∧ ε ≤ height Q (z.1,a.val.y z.1) ∧
      radiusSq (z.1,a.val.y z.1) ≤ R
    rw [he']
    exact ⟨hx, hv, hr⟩
  rw [hi]
  exact hc.image continuous_fst

/-- Strict inequalities allow motion to either side while remaining in the
compact truncation. -/
private theorem two_sides (a : MaxArc Q) {x ε R : ℝ} (hx : x ∈ a.val.I)
    (hv : ε < height Q (x, a.val.y x)) (hr : radiusSq (x, a.val.y x) < R) :
    (∃ t ∈ truncated a ε R, t < x) ∧ (∃ t ∈ truncated a ε R, x < t) := by
  have ht : ContinuousAt (fun t => (t, a.val.y t)) x :=
    continuousAt_id.prodMk (a.val.dy x hx).continuousAt
  have h : truncated a ε R ∈ 𝓝 x := by
    filter_upwards [a.val.domain.mem_nhds hx,
      ((continuous_height Q).continuousAt.comp ht).eventually (lt_mem_nhds hv),
      (continuous_radiusSq.continuousAt.comp ht).eventually (gt_mem_nhds hr)]
      with t hI hv' hr'
    exact ⟨hI, hv'.le, hr'.le⟩
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨u, hu, hu'⟩ := exists_between hl
  obtain ⟨v, hv, hv'⟩ := exists_between hr
  exact ⟨⟨u, hsub ⟨hu, hu'.trans hr⟩, hu'⟩, ⟨v, hsub ⟨hl.trans hv, hv'⟩, hv⟩⟩

/-- Each marked graph contributes *two distinct* points on the cutting
curves. Here R denotes the squared radius. -/
theorem both (a : MaxArc Q) {x ε R : ℝ} (hx : x ∈ a.val.I) (he : 0 < ε)
    (he' : ε < |value a.val.y (pderiv 1 Q) x|) (hr : x^2 + (a.val.y x)^2 < R) :
    ∃ l ∈ a.val.I, ∃ r ∈ a.val.I, l < r ∧
      (|value a.val.y (pderiv 1 Q) l| = ε ∨ l^2 + (a.val.y l)^2 = R) ∧
      (|value a.val.y (pderiv 1 Q) r| = ε ∨ r^2 + (a.val.y r)^2 = R) := by
  let S := truncated a ε R
  have hS : IsCompact S := compact_truncated a he
  have hxS : x ∈ S := ⟨hx, he'.le, hr.le⟩
  obtain ⟨l, hl, hmin⟩ := hS.exists_isMinOn ⟨x, hxS⟩ continuous_id.continuousOn
  obtain ⟨r, hrS, hmax⟩ := hS.exists_isMaxOn ⟨x, hxS⟩ continuous_id.continuousOn
  obtain ⟨t, ht, htx⟩ := (two_sides a hx he' hr).1
  have hlr : l < r := lt_of_lt_of_le (lt_of_le_of_lt (hmin ht) htx) (hmax hxS)
  refine ⟨l, hl.1, r, hrS.1, hlr, ?_, ?_⟩
  · rcases hl.2.1.eq_or_lt with hv | hv
    · exact Or.inl hv.symm
    rcases hl.2.2.eq_or_lt with hb | hb
    · exact Or.inr hb
    obtain ⟨u, hu, hu'⟩ := (two_sides a hl.1 hv hb).1
    exact ((not_le_of_gt hu') (hmin hu)).elim
  · rcases hrS.2.1.eq_or_lt with hv | hv
    · exact Or.inl hv.symm
    rcases hrS.2.2.eq_or_lt with hb | hb
    · exact Or.inr hb
    obtain ⟨v, hv, hv'⟩ := (two_sides a hrS.1 hv hb).2
    exact ((not_le_of_gt hv') (hmax hv)).elim

end LegendreGraphs
