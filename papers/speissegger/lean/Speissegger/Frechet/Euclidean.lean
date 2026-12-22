module

public import Speissegger.Frechet.Gauge
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! # Euclidean distance in the plane -/

noncomputable section
open Set Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Frechet.Gauge

def point (v : Pair) : ℂ := Complex.equivRealProdCLM.symm v

theorem distance_sq (x y : Pair) : dist (point x) (point y) ^ 2 =
    (x.1-y.1)*(x.1-y.1)+(x.2-y.2)*(x.2-y.2) := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply]
  rfl

theorem far_euclidean : Definable sourceAtoms
    {z : ℝ × Pair × Pair | z.1 ≤ dist (point z.2.1) (point z.2.2)} := by
  let z := DefMap.var (T := sourceAtoms) (X := ℝ × Pair × Pair)
  let p := z.snd.fst.fst.sub z.snd.snd.fst
  let q := z.snd.fst.snd.sub z.snd.snd.snd
  have hd := (def_le z.fst (DefMap.const 0)).union
    (def_le (z.fst.smul z.fst) ((p.smul p).add (q.smul q)))
  convert hd using 1
  refine Set.ext fun ⟨e,x,y⟩ => ?_
  change e ≤ dist (point x) (point y) ↔ e ≤ 0 ∨
    e*e ≤ (x.1-y.1)*(x.1-y.1)+(x.2-y.2)*(x.2-y.2)
  rw [← distance_sq]
  have hn : 0 ≤ dist (point x) (point y) := dist_nonneg
  by_cases h : e ≤ 0
  · exact ⟨fun _ => .inl h,fun _ => h.trans hn⟩
  simp only [h,false_or,← pow_two,sq_le_sq₀ (le_of_not_ge h) hn]

def euclidean : Gauge := ⟨ℂ,point,Complex.equivRealProdCLM.symm.continuous,far_euclidean⟩

theorem euclidean_compatible : euclidean.Compatible :=
  euclidean.compatible_of_inducing Complex.equivRealProdCLM.symm.toHomeomorph.isInducing

theorem euclidean_dist (x y : Pair) :
    dist (euclidean.φ x) (euclidean.φ y) = Real.sqrt ((x.1-y.1)^2+(x.2-y.2)^2) := by
  change dist (point x) (point y) = _
  rw [pow_two,pow_two,← distance_sq,Real.sqrt_sq dist_nonneg]

end Speissegger.Frechet.Gauge
