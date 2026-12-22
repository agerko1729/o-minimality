module

public import Speissegger.SphereCycles.System
public import Mathlib.Analysis.Normed.Lp.ProdLp

@[expose] public section

/-!
# Measuring the original spherical distance in a plane chart

Only the restriction of the distance comparison to the sphere must
be definable. The chordal and maximum metrics are two examples.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.SphereCycles
open Sphere

set_option autoImplicit false

structure Gauge where
  Y : Type
  [metric : PseudoMetricSpace Y]
  φ : Space → Y
  continuous : ContinuousOn φ globe
  named : Definable sourceAtoms {z : ℝ × Pair |
    z.2.1 ∈ globe ∧ z.2.2 ∈ globe ∧ z.1 ≤ dist (φ z.2.1) (φ z.2.2)}

attribute [instance] Gauge.metric

namespace Gauge

variable (M : Gauge)

def Compatible : Prop :=
  ∀ z ∈ globe, ∀ δ > (0:ℝ), ∃ ε > (0:ℝ), ∀ w ∈ globe,
    dist (M.φ w) (M.φ z) < ε → dist w z < δ

theorem compatible_of_inducing (h : IsInducing M.φ) : M.Compatible := by
  intro z _ δ hδ
  have hn := Metric.ball_mem_nhds z hδ
  rw [h.nhds_eq_comap] at hn
  obtain ⟨U,hU,hsub⟩ := Filter.mem_comap.mp hn
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨ε,hε,fun w _ hw => hsub (he hw)⟩

def chart (n : Space) (hn : n ∈ globe) : Frechet.Gauge where
  Y := M.Y
  φ := M.φ ∘ paint n
  continuous := continuousOn_univ.mp (M.continuous.comp (paint_continuous n).continuousOn
    (fun z _ => (paint_visible hn z).1))
  named := by
    let p := DefMap.var (T := sourceAtoms) (X := ℝ × Plane × Plane)
    have h := (p.fst.pair ((paint_definable (DefMap.const n) p.snd.fst).pair
      (paint_definable (DefMap.const n) p.snd.snd))).test M.named
    convert h using 1
    exact Set.ext fun ⟨_,x,y⟩ =>
      ⟨fun hz => ⟨(paint_visible hn x).1,(paint_visible hn y).1,hz⟩,fun hz => hz.2.2⟩

theorem chart_compatible (hm : M.Compatible) {n : Space} (hn : n ∈ globe) :
    (M.chart n hn).Compatible := by
  intro z δ hd
  have hz := paint_visible hn z
  obtain ⟨r,hr,hU⟩ := Metric.continuousAt_iff.mp (read_continuousAt hn hz) δ hd
  obtain ⟨e,he,hs⟩ := hm (paint n z) hz.1 r hr
  refine ⟨e,he,fun w hw => ?_⟩
  simpa only [read_paint hn] using hU (hs (paint n w) (paint_visible hn w).1 hw)

theorem far_max : Definable sourceAtoms (Frechet.far Space) := by
  let z := DefMap.var (T := sourceAtoms) (X := ℝ × Pair)
  have hx := Frechet.def_abs_lt (z.snd.fst.fst.fst.sub z.snd.snd.fst.fst) z.fst
  have hy := Frechet.def_abs_lt (z.snd.fst.fst.snd.sub z.snd.snd.fst.snd) z.fst
  have ht := Frechet.def_abs_lt (z.snd.fst.snd.sub z.snd.snd.snd) z.fst
  convert ((hx.inter hy).inter ht).compl using 1
  ext z
  simp only [mem_compl_iff,mem_inter_iff,mem_ofPred_eq,Frechet.far,Prod.dist_eq,Real.dist_eq,id_eq,← max_lt_iff,not_lt]

def standard : Gauge where
  Y := Space
  φ := id
  continuous := continuousOn_id
  named := by
    let z := DefMap.var (T := sourceAtoms) (X := ℝ × Pair)
    exact (z.snd.fst.test globe_definable).inter ((z.snd.snd.test globe_definable).inter far_max)

theorem standard_compatible : standard.Compatible := fun _ _ δ hd => ⟨δ,hd,fun _ _ h => h⟩

def point : Space ≃ₜ WithLp 2 (ℂ × ℝ) :=
  (Complex.equivRealProdCLM.symm.toHomeomorph.prodCongr (Homeomorph.refl ℝ)).trans
    (WithLp.homeomorphProd 2 ℂ ℝ).symm

theorem chord_sq (x y : Space) : dist (point x) (point y)^2 =
    (x.1.1-y.1.1)^2+(x.1.2-y.1.2)^2+(x.2-y.2)^2 := by
  rw [WithLp.prod_dist_eq_of_L2,Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  change dist (Frechet.Gauge.point x.1) (Frechet.Gauge.point y.1)^2 + dist x.2 y.2^2 = _
  rw [Frechet.Gauge.distance_sq,Real.dist_eq,sq_abs,pow_two,pow_two,pow_two]

theorem far_chordal : Definable sourceAtoms
    {z : ℝ × Pair | z.1 ≤ dist (point z.2.1) (point z.2.2)} := by
  let z := DefMap.var (T := sourceAtoms) (X := ℝ × Pair)
  let p := z.snd.fst.fst.fst.sub z.snd.snd.fst.fst
  let q := z.snd.fst.fst.snd.sub z.snd.snd.fst.snd
  let r := z.snd.fst.snd.sub z.snd.snd.snd
  have hd := (Frechet.def_le z.fst (DefMap.const 0)).union
    (Frechet.def_le (z.fst.smul z.fst) (((p.smul p).add (q.smul q)).add (r.smul r)))
  convert hd using 1
  refine Set.ext fun ⟨e,x,y⟩ => ?_
  change e ≤ dist (point x) (point y) ↔ e ≤ 0 ∨
    e*e ≤ (x.1.1-y.1.1)*(x.1.1-y.1.1)+(x.1.2-y.1.2)*(x.1.2-y.1.2)+(x.2-y.2)*(x.2-y.2)
  simp only [← pow_two,← chord_sq]
  have hn : 0 ≤ dist (point x) (point y) := dist_nonneg
  by_cases h : e ≤ 0
  · exact ⟨fun _ => .inl h,fun _ => h.trans hn⟩
  simp only [h,false_or,sq_le_sq₀ (le_of_not_ge h) hn]

def chordal : Gauge where
  Y := WithLp 2 (ℂ × ℝ)
  φ := point
  continuous := point.continuous.continuousOn
  named := by
    let z := DefMap.var (T := sourceAtoms) (X := ℝ × Pair)
    exact (z.snd.fst.test globe_definable).inter ((z.snd.snd.test globe_definable).inter far_chordal)

theorem chordal_compatible : chordal.Compatible := chordal.compatible_of_inducing point.isInducing

theorem chordal_dist (x y : Space) :
    dist (chordal.φ x) (chordal.φ y) = Real.sqrt ((x.1.1-y.1.1)^2+(x.1.2-y.1.2)^2+(x.2-y.2)^2) := by
  change dist (point x) (point y) = _
  rw [← chord_sq,Real.sqrt_sq dist_nonneg]

end Gauge
end Speissegger.SphereCycles
