module
public import OrientationQuestion
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Homotopy.Lifting
public import Speissegger.Intrinsic.Radial

/-!
# Splitting the signs over the sphere

The two stereographic planes lift through a common value. The lifts
agree over their overlap because a punctured plane is connected.
We apply the resulting section to a bundle with two-point fibers.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Cyclicity
open Question
set_option autoImplicit false

private def patch (n : Surface) := {p : Surface | p.val ≠ pole n.val}
private def toSphere (n : Surface) (z : Plane) : Surface :=
  ⟨Sphere.paint n.val z, (Sphere.paint_visible n.property z).1⟩
private def toPlane (n p : Surface) : Plane := Sphere.read n.val p.val

private theorem patch_open (n : Surface) : IsOpen (patch n) :=
  isOpen_ne_fun continuous_subtype_val continuous_const

private theorem toSphere_cont (n : Surface) : Continuous (toSphere n) := by
  have h : Continuous (Sphere.paint n.val) := continuous_iff_continuousAt.mpr fun _ =>
    (Sphere.analytic_reflect analyticAt_const (Sphere.analytic_embed analyticAt_id)).continuousAt
  exact h.subtype_mk _

private theorem toPlane_cont (n : Surface) : ContinuousOn (toPlane n) (patch n) := by
  intro p hp
  exact ((Sphere.analytic_read n.property ⟨p.property,hp⟩).continuousAt.comp
    continuous_subtype_val.continuousAt).continuousWithinAt

private theorem chart_inv {n p : Surface} (hp : p ∈ patch n) :
    toSphere n (toPlane n p) = p :=
  Subtype.ext (Sphere.paint_read n.property ⟨p.property,hp⟩)

private def east : Surface := ⟨((1,0),0), by norm_num [sphere,dot]⟩
private def north : Surface := ⟨((0,0),1), by norm_num [sphere,dot]⟩

private theorem both : east ∈ patch east ∩ patch north := by
  constructor <;> intro h <;> have he := congrArg Prod.snd h <;>
    norm_num [east,north,pole,reflect,dot] at he

private theorem covered : patch east ∪ patch north = univ := by
  have hn : pole east.val ≠ pole north.val := by
    intro h
    have he := congrArg Prod.snd h
    norm_num [east,north,pole,reflect,dot] at he
  refine eq_univ_of_forall fun p => ?_
  by_cases hp : p.val = pole east.val
  · exact Or.inr (fun he => hn (hp.symm.trans he))
  exact Or.inl hp

private theorem overlap : IsPreconnected (patch east ∩ patch north) := by
  have hp : (toSphere east 0).val = pole north.val := by
    change fromChart east.val (0,0) = pole north.val
    ext <;> norm_num [east,north,fromChart,pole,reflect,dot]
  have he : patch east ∩ patch north = toSphere east '' ({0}ᶜ : Set Plane) := by
    ext p
    constructor
    · rintro ⟨h₁,h₂⟩
      refine ⟨toPlane east p, ?_, chart_inv h₁⟩
      intro hz
      change toPlane east p = 0 at hz
      apply h₂
      rw [← chart_inv h₁, hz, hp]
    rintro ⟨z,hz,rfl⟩
    refine ⟨(Sphere.paint_visible east.property z).2, fun hf => ?_⟩
    have hi : Function.Injective (toSphere east) :=
      (show Function.LeftInverse (toPlane east) (toSphere east) from
        Sphere.read_paint east.property).injective
    exact hz (hi (Subtype.ext (hf.trans hp.symm)))
  have hr : 1 < Module.rank ℝ Plane := by
    rw [← Module.finrank_eq_rank]
    norm_num [Plane, Module.finrank_prod]
  rw [he]
  exact (isConnected_compl_singleton_of_one_lt_rank hr _).isPreconnected.image _
    (toSphere_cont east).continuousOn

/-- A covering with a point above the equator admits a continuous section. -/
private theorem sphere_section {Y : Type} [TopologicalSpace Y] {π : Y → Surface}
    (cov : IsCoveringMap π) {y : Y} (hy : π y = east) :
    ∃ g : Surface → Y, Continuous g ∧ ∀ p, π (g p) = p := by
  classical
  have lift (n : Surface) (hn : east ∈ patch n) :
      ∃ g : Surface → Y, ContinuousOn g (patch n) ∧ g east = y ∧
        ∀ p ∈ patch n, π (g p) = p := by
    let φ : C(Plane, Surface) := ⟨toSphere n, toSphere_cont n⟩
    obtain ⟨l,⟨hl,he⟩,_⟩ := cov.existsUnique_continuousMap_lifts φ (toPlane n east) y
      (hy.trans (chart_inv hn).symm)
    refine ⟨l ∘ toPlane n, l.continuous.comp_continuousOn (toPlane_cont n), hl, ?_⟩
    exact fun p hp => (congrFun he (toPlane n p)).trans (chart_inv hp)
  obtain ⟨g,hg,hy₁,he⟩ := lift east both.1
  obtain ⟨k,hk,hy₂,hf⟩ := lift north both.2
  have hagree : EqOn g k (patch east ∩ patch north) :=
    cov.eqOn_of_comp_eqOn overlap (hg.mono inter_subset_left) (hk.mono inter_subset_right)
      (fun p hp => (he p hp.1).trans (hf p hp.2).symm) both (hy₁.trans hy₂.symm)
  let t := (patch east).piecewise g k
  have h₁ : EqOn t g (patch east) := fun p hp => ite_eq_left hp
  have h₂ : EqOn t k (patch north) := by
    intro p hp
    by_cases h : p ∈ patch east
    · exact (h₁ h).trans (hagree ⟨h,hp⟩)
    exact ite_eq_right h
  have ht := (continuousOn_union_iff_of_isOpen (patch_open east) (patch_open north)).mpr
    ⟨hg.congr h₁, hk.congr h₂⟩
  rw [covered,continuousOn_univ] at ht
  refine ⟨t,ht,fun p => ?_⟩
  rcases (covered.symm ▸ mem_univ p) with h | h
  · rw [h₁ h,he p h]
  rw [h₂ h,hf p h]

variable {m : ℕ}

/-- The local coordinates of a continuous section are constant on
each preconnected patch, since the fiber is discrete. -/
private theorem bundle_signs (Z : FiberBundleCore (Fin m) Surface Bool)
    (hc : ∀ i, IsPreconnected (Z.baseSet i)) :
    ∃ s : Fin m → Bool, ∀ i j x, x ∈ Z.baseSet i ∩ Z.baseSet j →
      Z.coordChange i j x (s i) = s j := by
  have cov : IsCoveringMap Z.proj := FiberBundle.isCoveringMap
  let y : Z.TotalSpace := ⟨east,true⟩
  obtain ⟨g,hg,he⟩ := sphere_section cov (show Z.proj y = east from rfl)
  let v := fun i x => ((Z.localTriv i) (g x)).2
  have ht (i) : ContinuousOn (v i) (Z.baseSet i) := by
    have hs : MapsTo g (Z.baseSet i) (Z.localTriv i).source := by
      intro x hx
      change Z.proj (g x) ∈ Z.baseSet i
      rwa [he]
    exact ((Z.localTriv i).continuousOn.comp hg.continuousOn hs).snd
  have hconst (i) : ∃ b : Bool, ∀ x ∈ Z.baseSet i, v i x = b := by
    by_cases h : (Z.baseSet i).Nonempty
    · obtain ⟨x,hx⟩ := h
      exact ⟨v i x, fun _ hy => (hc i).constant (ht i) hy hx⟩
    exact ⟨true,fun x hx => (h ⟨x,hx⟩).elim⟩
  choose s hs using hconst
  refine ⟨s, fun i j x hx => ?_⟩
  let b : Bool := (g x).2
  have hv (k) : v k x = Z.coordChange (Z.indexAt x) k x b := by
    change Z.coordChange (Z.indexAt (Z.proj (g x))) k (Z.proj (g x)) b = _
    rw [he]
  rw [← hs i x hx.1, ← hs j x hx.2, hv, hv]
  exact Z.coordChange_comp _ _ _ _ ⟨⟨Z.mem_baseSet_at x,hx.1⟩,hx.2⟩ b

private def twist (r : ℝ) (b : Bool) := if 0 < r then b else !b

private theorem twist_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (b : Bool) :
    twist y (twist x b) = twist (y*x) b := by
  unfold twist
  rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy
  · simp [hx.not_gt,hy.not_gt,mul_pos_of_neg_of_neg hy hx]
  · simp [hx.not_gt,hy,(mul_neg_of_pos_of_neg hy hx).not_gt]
  · simp [hx,hy.not_gt,(mul_neg_of_neg_of_pos hy hx).not_gt]
  · simp [hx,hy,mul_pos hy hx]

private theorem twist_cont {U : Set Surface} {f : Surface → ℝ}
    (ho : IsOpen U) (hc : ContinuousOn f U) (hn : ∀ x ∈ U, f x ≠ 0) :
    ContinuousOn (fun p : Surface × Bool => twist (f p.1) p.2) (U ×ˢ univ) := by
  intro p hp
  have h : ContinuousAt (fun p : Surface × Bool => f p.1) p :=
    (hc.continuousAt (ho.mem_nhds hp.1)).comp continuous_fst.continuousAt
  rcases lt_or_gt_of_ne (hn _ hp.1) with hl | hl
  · have hh : Continuous (fun p : Surface × Bool => !p.2) :=
      (show Continuous Bool.not from continuous_of_discreteTopology).comp continuous_snd
    refine (hh.continuousAt.congr ?_).continuousWithinAt
    filter_upwards [h.tendsto.eventually (gt_mem_nhds hl)] with q hq
    simp [twist,hq.not_gt]
  refine (continuous_snd.continuousAt.congr ?_).continuousWithinAt
  filter_upwards [h.tendsto.eventually (lt_mem_nhds hl)] with q hq
  simp [twist,hq]

/-- At regular points the generator cancels from the triple-overlap
equation. Continuity extends the equation across common zeros. -/
private theorem cocycle {U : Fin m → Set Surface} {V : Fin m → Surface → Space}
    {f : Fin m → Fin m → Surface → ℝ} (ho : ∀ i, IsOpen (U i))
    (hz : ∀ i x, x ∉ U i → V i x = 0)
    (hc : ∀ i j, ContinuousOn (f i j) (U i ∩ U j))
    (he : ∀ i j x, x ∈ U i ∩ U j → V j x = f i j x • V i x)
    (hd : Dense {x | ∃ i, V i x ≠ 0}) (i j k : Fin m) :
    EqOn (fun x => f j k x * f i j x) (f i k) (U i ∩ U j ∩ U k) := by
  let B := U i ∩ U j ∩ U k
  have hf : EqOn (fun x => f j k x * f i j x) (f i k) (B ∩ {x | ∃ i, V i x ≠ 0}) := by
    rintro x ⟨⟨⟨hi,hj⟩,hk⟩,l,hl⟩
    have hm : x ∈ U l := by by_contra h; exact hl (hz l x h)
    have hn : V i x ≠ 0 := by
      intro h
      exact hl (by rw [he i l x ⟨hi,hm⟩,h,smul_zero])
    apply smul_left_injective ℝ hn
    change (f j k x * f i j x) • V i x = f i k x • V i x
    rw [mul_smul,← he i j x ⟨hi,hj⟩,← he j k x ⟨hj,hk⟩,← he i k x ⟨hi,hk⟩]
  exact hf.of_subset_closure
    (((hc j k).mono (fun _ h => ⟨h.1.2,h.2⟩)).mul ((hc i j).mono inter_subset_left))
    ((hc i k).mono (fun _ h => ⟨h.1.1,h.2⟩)) inter_subset_left
    (hd.open_subset_closure_inter (((ho i).inter (ho j)).inter (ho k)))

private theorem sign_factor {s : Fin m → Bool} {i j : Fin m} {r : ℝ}
    (h : twist r (s i) = s j) : sign s j * |r| * sign s i = r := by
  unfold sign
  rw [← h]
  unfold twist
  by_cases hpos : 0 < r
  · rw [ite_eq_left hpos,abs_of_pos hpos]
    cases s i <;> simp
  rw [ite_eq_right hpos,abs_of_nonpos (le_of_not_gt hpos)]
  cases s i <;> simp

theorem sign_choice : SignChoice := by
  classical
  intro A a m G U hu hcover hz hh hd
  rcases hd with hd | hall
  swap
  · refine ⟨fun _ => true, fun p hp => ⟨0,0,fun _ => le_rfl,fun i => ?_⟩⟩
    simpa using hall i ⟨p,hp⟩
  choose f hc he using hh
  have hmul := cocycle (V := fun i x => G i (a,x.val)) (fun i => (hu i).1) hz hc
    (fun i j x h => (he i j x h).2) hd
  have hself (i) (x) (hx : x ∈ U i) : f i i x = 1 := by
    have h : f i i x * f i i x = f i i x * 1 := by
      simpa using (hmul i i i ⟨⟨hx,hx⟩,hx⟩)
    exact mul_left_cancel₀ (he i i x ⟨hx,hx⟩).1 h
  let Z : FiberBundleCore (Fin m) Surface Bool := {
    baseSet := U
    isOpen_baseSet := fun i => (hu i).1
    indexAt := fun x => (hcover x).choose
    mem_baseSet_at := fun x => (hcover x).choose_spec
    coordChange := fun i j x => twist (f i j x)
    coordChange_self := by intro i x hx b; simp [hself i x hx,twist]
    continuousOn_coordChange := fun i j => twist_cont ((hu i).1.inter (hu j).1) (hc i j)
      (fun x h => (he i j x h).1)
    coordChange_comp := by
      intro i j k x hx b
      rw [twist_mul (he i j x hx.1).1 (he j k x ⟨hx.1.2,hx.2⟩).1]
      exact congrArg (fun r => twist r b) (hmul i j k hx) }
  obtain ⟨s,hs⟩ := bundle_signs Z (fun i => (hu i).2)
  refine ⟨s,fun p hp => ?_⟩
  let x : Surface := ⟨p,hp⟩
  obtain ⟨i,hi⟩ := hcover x
  let c := fun j => if x ∈ U j then |f i j x| else 0
  refine ⟨sign s i • G i (a,p),c,?_,?_⟩
  · intro j
    unfold c
    split <;> positivity
  intro j
  by_cases hj : x ∈ U j
  · have hsg : twist (f i j x) (s i) = s j := hs i j x ⟨hi,hj⟩
    rw [show c j = |f i j x| from ite_eq_left hj, ← mul_smul, sign_factor hsg]
    exact (he i j x ⟨hi,hj⟩).2
  rw [show c j = 0 from ite_eq_right hj,mul_zero,zero_smul]
  exact hz j x hj

private theorem surface_connected : PreconnectedSpace Surface := by
  have hp (n : Surface) : IsPreconnected (patch n) := by
    have hr : patch n = range (toSphere n) := by
      ext p
      constructor
      · exact fun h => ⟨_, chart_inv h⟩
      rintro ⟨z,rfl⟩
      exact (Sphere.paint_visible n.property z).2
    rw [hr, ← image_univ]
    exact isPreconnected_univ.image _ (toSphere_cont n).continuousOn
  constructor
  rw [← covered]
  exact IsPreconnected.union east both.1 both.2 (hp east) (hp north)

/-- Near any closure point of the open zero locus, the generator
vanishes on an open set in a chart ball. Analyticity propagates this
vanishing through the ball, then compatibility through the patches. -/
private theorem dense_or_zero {U : Fin m → Set Surface} {V : Fin m → Surface → Space}
    (ho : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (hzero : ∀ i x, x ∈ U i → V i x = 0 → ∀ j, V j x = 0)
    (ha : ∀ i (x : Surface), x ∈ U i → ∃ H : Space → Space,
      AnalyticAt ℝ H x.val ∧ ∀ᶠ y in 𝓝 x, H y.val = V i y) :
    Dense {x : Surface | ∃ i, V i x ≠ 0} ∨ ∀ i x, V i x = 0 := by
  classical
  let T := {x : Surface | ∀ i, V i x = 0}
  have hc : IsClosed (interior T) := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨i,hi⟩ := hcov x
    obtain ⟨n,hn⟩ : ∃ n, x ∈ patch n := by
      rcases (covered.symm ▸ mem_univ x) with h | h
      · exact ⟨east,h⟩
      exact ⟨north,h⟩
    let z := toPlane n x
    let R := V i ∘ toSphere n
    have hr : AnalyticAt ℝ R z := by
      obtain ⟨H,hH,he⟩ := ha i x hi
      have hh : AnalyticAt ℝ H (Sphere.paint n.val z) := by
        change AnalyticAt ℝ H (toSphere n z).val
        rw [chart_inv hn]
        exact hH
      have hp : AnalyticAt ℝ (Sphere.paint n.val) z :=
        Sphere.analytic_reflect analyticAt_const (Sphere.analytic_embed analyticAt_id)
      apply (hh.comp hp).congr
      have ht : Tendsto (toSphere n) (𝓝 z) (𝓝 x) := by
        rw [← chart_inv hn]
        exact (toSphere_cont n).continuousAt
      exact ht.eventually he
    obtain ⟨r,hrp,hball⟩ := Metric.mem_nhds_iff.mp hr.eventually_analyticAt
    let B := Metric.ball z r
    have han : AnalyticOnNhd ℝ R B := hball
    have hb : ∀ᶠ y in 𝓝 x, y ∈ patch n ∧ toPlane n y ∈ B :=
      ((patch_open n).eventually_mem hn).and
        (((toPlane_cont n).continuousAt ((patch_open n).mem_nhds hn))
          (Metric.ball_mem_nhds _ hrp))
    obtain ⟨y,⟨hy,hyb⟩,hyt⟩ := mem_closure_iff_nhds.mp hx _ hb
    have hev : R =ᶠ[𝓝 (toPlane n y)] 0 := by
      have ht : T ∈ 𝓝 (toSphere n (toPlane n y)) := by
        rw [chart_inv hy]
        exact mem_interior_iff_mem_nhds.mp hyt
      filter_upwards [(toSphere_cont n).continuousAt ht] with w hw
      exact hw i
    have he := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball z r).isPreconnected hyb hev
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hb, (ho i).mem_nhds hi] with y hy hyi
    refine hzero i y hyi ?_
    rw [← chart_inv hy.1]
    exact he hy.2
  have := surface_connected
  rcases isClopen_iff.mp ⟨hc,isOpen_interior⟩ with h | h
  · left
    have he : Tᶜ = {x : Surface | ∃ i, V i x ≠ 0} := by
      ext x
      simp [T]
    rw [← he]
    exact interior_eq_empty_iff_dense_compl.mp h
  right
  exact fun i x => (interior_subset (h.symm ▸ mem_univ x) : x ∈ T) i

theorem analytic_sign_choice : AnalyticSignChoice := by
  intro A a m G U hu hcover hz hh ha
  refine sign_choice A a m G U hu hcover hz hh
    (dense_or_zero (V := fun i x => G i (a,x.val)) (fun i => (hu i).1) hcover ?_ ha)
  intro i x hi he j
  by_cases hj : x ∈ U j
  · obtain ⟨f,_,hf⟩ := hh i j
    rw [(hf x ⟨hi,hj⟩).2,he,smul_zero]
  exact hz j x hj

end Speissegger.Cyclicity
